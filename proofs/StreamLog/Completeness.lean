/-
StreamLog v0.11, §4.3: the groundwork of **Theorem 5(b) (completeness by lifting)**.

The sketch of §4.3 lifts a ground proof of a goal to a path of the search tree by
induction on the *size* of the proof: a call is replaced by the body of a clause threaded
before the rest, whose proof is the callee's proof followed by the rest's, so it is not
a sub-derivation, only a smaller one. A `Prop` has no size, so the derivations are taken
with their number of steps (`DerivesN`, equivalent to `Derives`: `Derives.sized`,
`DerivesN.derives`). A built-in step counts one more than its number of arguments, since
S-BUILTIN puts one equation for each output in front of the rest.

The lemmas here are the converses of those that soundness used (`Witness.lean`), on sized
derivations, each keeping the size or adding sizes: agreement on the variables of the goal
(`DerivesN.congr`), substitution (`DerivesN.subst`, the converse of `Holds.of_subst`),
threading (`DerivesN.thread`, of `Holds.thread`), the equations of S-BUILTIN
(`DerivesN.eqs`, of `Holds.eqs`), and renaming into a variant (`DerivesN.ren`, of
`Derives.pull`).
-/
import StreamLog.Theorem5
import StreamLog.SearchProgress
import StreamLog.Realize
import StreamLog.Variants

namespace StreamLog

variable {P : Program} {cls : Sym → List (List Var × Goal)} {W : Ty → Term → Prop}

/-- A derivation (`Derives`) with its number of steps. -/
inductive DerivesN (P : Program) (cls : Sym → List (List Var × Goal)) (W : Ty → Term → Prop) :
    Nat → Subst → Goal → Prop where
  | nil {σ : Subst} : DerivesN P cls W 0 σ .nil
  | unify {n : Nat} {σ : Subst} {t₁ t₂ : Term} {G : Goal} :
      t₁.subst σ = t₂.subst σ → DerivesN P cls W n σ G →
      DerivesN P cls W (n + 1) σ (.unify t₁ t₂ G)
  | ex {n : Nat} {σ : Subst} {x : Var} {τ : Ty} {G : Goal} (v : Term) :
      W τ v → DerivesN P cls W n (σ.upd x v) G → DerivesN P cls W (n + 1) σ (.ex x τ G)
  | builtin {n : Nat} {σ : Subst} {b : Sym} {ū : List Term} {G : Goal} {sch : Schema} :
      P.D.builtinSig b = some sch →
      P.Completes b sch (pick .inp sch.modes (Term.substL σ ū)) (pick .out sch.modes (Term.substL σ ū)) →
      DerivesN P cls W n σ G → DerivesN P cls W (n + ū.length + 1) σ (.call (.builtin b) ū G)
  | call {m n : Nat} {σ : Subst} {p : Ref} {ū : List Term} {G : Goal} {c : List Var × Goal}
      (σ' : Subst) :
      c ∈ cls p.sym → c.1.length = ū.length →
      (∀ y, Subst.zip c.1 ū y ≠ none → σ'.app y = ((Subst.zip c.1 ū).app y).subst σ) →
      DerivesN P cls W m σ' (c.2.tsubst p.inst) → DerivesN P cls W n σ G →
      DerivesN P cls W (m + n + 1) σ (.call (.user p) ū G)
  | neg {n : Nat} {σ : Subst} {q : PredSym} {ū : List Term} {G : Goal} :
      P.NegHolds σ q ū → DerivesN P cls W n σ G → DerivesN P cls W (n + 1) σ (.neg q ū G)
  | agg {n : Nat} {σ : Subst} {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
      {ū : List Term} {G : Goal} :
      P.AggHolds σ k d zs p ū → DerivesN P cls W n σ G →
      DerivesN P cls W (n + 2) σ (.agg k d zs p ū G)

/-- Every derivation has a size. -/
theorem Derives.sized {σ : Subst} {G : Goal} (h : Derives P cls W σ G) :
    ∃ n, DerivesN P cls W n σ G := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | unify he _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .unify he h⟩
  | ex v hv _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .ex v hv h⟩
  | builtin hb hc _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .builtin hb hc h⟩
  | call σ' hc hlen hpar _ _ ihb ihg =>
    obtain ⟨m, hb⟩ := ihb
    obtain ⟨n, hg⟩ := ihg
    exact ⟨_, .call σ' hc hlen hpar hb hg⟩
  | neg hn _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .neg hn h⟩
  | agg ha _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .agg ha h⟩

/-- A sized derivation is a derivation. -/
theorem DerivesN.derives {n : Nat} {σ : Subst} {G : Goal} (h : DerivesN P cls W n σ G) :
    Derives P cls W σ G := by
  induction h with
  | nil => exact .nil
  | unify he _ ih => exact .unify he ih
  | ex v hv _ ih => exact .ex v hv ih
  | builtin hb hc _ ih => exact .builtin hb hc ih
  | call σ' hc hlen hpar _ _ ihb ihg => exact .call σ' hc hlen hpar ihb ihg
  | neg hn _ ih => exact .neg hn ih
  | agg ha _ ih => exact .agg ha ih

/-- A derivation depends on the environment only at the variables of the goal. -/
theorem DerivesN.congr {n : Nat} {σ : Subst} {G : Goal} (h : DerivesN P cls W n σ G) :
    ∀ {σ' : Subst}, (∀ x, x ∈ G.vars → σ.app x = σ'.app x) → DerivesN P cls W n σ' G := by
  induction h with
  | nil => intro _ _; exact .nil
  | @unify n σ t₁ t₂ G he _ ih =>
    intro σ' hag
    refine .unify ?_ (ih fun x hx => hag x (Goal.mem_vars_unify.2 (Or.inr (Or.inr hx))))
    rw [← Term.subst_congr t₁ (fun x hx => hag x (Goal.mem_vars_unify.2 (Or.inl hx))),
      ← Term.subst_congr t₂ (fun x hx => hag x (Goal.mem_vars_unify.2 (Or.inr (Or.inl hx))))]
    exact he
  | @ex n σ x τ G v hv _ ih =>
    intro σ' hag
    refine .ex v hv (ih fun y hy => ?_)
    by_cases hyx : y = x
    · subst hyx; rw [Subst.app_upd_self, Subst.app_upd_self]
    · rw [Subst.app_upd_ne _ hyx, Subst.app_upd_ne _ hyx]
      exact hag y (Goal.mem_vars_ex.2 (Or.inr hy))
  | @builtin n σ b ū G sch hb hc _ ih =>
    intro σ' hag
    have e : Term.substL σ ū = Term.substL σ' ū :=
      Term.substL_congr ū (fun x hx => hag x (Goal.mem_vars_call.2 (Or.inl hx)))
    rw [e] at hc
    exact .builtin hb hc (ih fun x hx => hag x (Goal.mem_vars_call.2 (Or.inr hx)))
  | @call m n σ p ū G c σb hc hlen hpar hbody _ _ ih =>
    intro σ' hag
    refine .call σb hc hlen (fun y hy => ?_) hbody
      (ih fun x hx => hag x (Goal.mem_vars_call.2 (Or.inr hx)))
    rw [hpar y hy]
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hy
    rw [Subst.app_of_some hu]
    exact Term.subst_congr u (fun x hx => hag x (Goal.mem_vars_call.2
      (Or.inl (Term.mem_varsL.2 ⟨u, Subst.zip_some_mem hu, hx⟩))))
  | @neg n σ q ū G hn _ ih =>
    intro σ' hag
    exact .neg (hn.congr (fun x hx => hag x (Goal.mem_vars_neg.2 (Or.inl hx))))
      (ih fun x hx => hag x (Goal.mem_vars_neg.2 (Or.inr hx)))
  | @agg n σ k d zs p ū G ha _ ih =>
    intro σ' hag
    exact .agg (ha.congr (fun x hx => hag x (Goal.mem_vars_agg.2 (Or.inl hx)))
        (fun x hx _ => hag x (Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inl hx))))))
      (ih fun x hx => hag x (Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inr hx)))))

/-- The free variables of a goal: those not bound by an `∃` before their occurrence. -/
def Goal.fv : Goal → List Var
  | .nil => []
  | .unify t₁ t₂ G => t₁.vars ++ t₂.vars ++ G.fv
  | .call _ ū G => Term.varsL ū ++ G.fv
  | .ex x _ G => G.fv.filter (fun y => y ≠ x)
  | .neg _ ū G => Term.varsL ū ++ G.fv
  | .agg _ d zs _ ū G => d.vars ++ (Term.varsL ū).filter (fun y => y ∉ zs.map Prod.fst) ++ G.fv

/-- A derivation depends on the environment only at the free variables of the goal. -/
theorem DerivesN.congr_fv {n : Nat} {σ : Subst} {G : Goal} (h : DerivesN P cls W n σ G) :
    ∀ {σ' : Subst}, (∀ x, x ∈ G.fv → σ.app x = σ'.app x) → DerivesN P cls W n σ' G := by
  induction h with
  | nil => intro _ _; exact .nil
  | @unify n σ t₁ t₂ G he _ ih =>
    intro σ' hag
    refine .unify ?_ (ih fun x hx => hag x (by simp [Goal.fv, hx]))
    rw [← Term.subst_congr t₁ (fun x hx => hag x (by simp [Goal.fv, hx])),
      ← Term.subst_congr t₂ (fun x hx => hag x (by simp [Goal.fv, hx]))]
    exact he
  | @ex n σ x τ G v hv _ ih =>
    intro σ' hag
    refine .ex v hv (ih fun y hy => ?_)
    by_cases hyx : y = x
    · subst hyx; rw [Subst.app_upd_self, Subst.app_upd_self]
    · rw [Subst.app_upd_ne _ hyx, Subst.app_upd_ne _ hyx]
      exact hag y (by simp [Goal.fv, hy, hyx])
  | @builtin n σ b ū G sch hb hc _ ih =>
    intro σ' hag
    have e : Term.substL σ ū = Term.substL σ' ū :=
      Term.substL_congr ū (fun x hx => hag x (by simp [Goal.fv, hx]))
    rw [e] at hc
    exact .builtin hb hc (ih fun x hx => hag x (by simp [Goal.fv, hx]))
  | @call m n σ p ū G c σb hc hlen hpar hbody _ _ ih =>
    intro σ' hag
    refine .call σb hc hlen (fun y hy => ?_) hbody (ih fun x hx => hag x (by simp [Goal.fv, hx]))
    rw [hpar y hy]
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hy
    rw [Subst.app_of_some hu]
    exact Term.subst_congr u (fun x hx => hag x (by
      simp only [Goal.fv, List.mem_append]
      exact Or.inl (Term.mem_varsL.2 ⟨u, Subst.zip_some_mem hu, hx⟩)))
  | @neg n σ q ū G hn _ ih =>
    intro σ' hag
    exact .neg (hn.congr (fun x hx => hag x (by simp [Goal.fv, hx])))
      (ih fun x hx => hag x (by simp [Goal.fv, hx]))
  | @agg n σ k d zs p ū G ha _ ih =>
    intro σ' hag
    exact .agg (ha.congr (fun x hx => hag x (by simp [Goal.fv, hx]))
        (fun x hx hn => hag x (by simp [Goal.fv, hx, hn])))
      (ih fun x hx => hag x (by simp [Goal.fv, hx]))

/-- The converse of `Holds.of_subst`: a goal evaluated under `θ` then `σ` holds
substituted by `θ` under `σ`, where the binders of the goal are apart from the terms that
`θ` puts in. -/
theorem DerivesN.subst : ∀ (G : Goal) {n : Nat} {σ θ : Subst},
    DerivesN P cls W n (θ.comp σ) G →
    (∀ y, y ∈ G.bv → ∀ z t, θ z = some t → y ∉ t.vars) → DerivesN P cls W n σ (G.subst θ)
  | .nil, _, _, _, h, _ => by cases h; exact .nil
  | .unify t₁ t₂ G, _, σ, θ, h, hap => by
    cases h with
    | unify he hG =>
      refine .unify ?_ (DerivesN.subst G hG hap)
      rw [Term.subst_comp, Term.subst_comp]
      exact he
  | .call (.builtin b) ū G, _, σ, θ, h, hap => by
    cases h with
    | builtin hb hc hG =>
      have := DerivesN.builtin (P := P) (cls := cls) (W := W) (ū := Term.substL θ ū) hb
        (by rw [Term.substL_comp]; exact hc) (DerivesN.subst G hG hap)
      rwa [Term.length_substL] at this
  | .call (.user p) ū G, _, σ, θ, h, hap => by
    cases h with
    | @call m n _ _ _ _ c σb hc hlen hpar hbody hG =>
      refine .call σb hc (by rw [hlen, Term.length_substL]) (fun y hy => ?_) hbody
        (DerivesN.subst G hG hap)
      have hz := Subst.zip_substL θ c.1 ū y
      obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.1 hy
      rw [hz] at hu'
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hu'
      have hzu : Subst.zip c.1 (Term.substL θ ū) y = some (u.subst θ) := by rw [hz, hu]; rfl
      rw [hpar y (by rw [hu]; simp), Subst.app_of_some hzu, Subst.app_of_some hu,
        Term.subst_comp]
  | .ex x τ G, _, σ, θ, h, hap => by
    cases h with
    | ex v hv hG =>
      refine .ex v hv ?_
      refine DerivesN.subst G (θ := θ.erase x) (DerivesN.congr hG (fun y _ => ?_))
        (fun y hy z t hzt => hap y (List.mem_cons_of_mem _ hy) z t (by
          simp only [Subst.erase] at hzt
          split at hzt
          · cases hzt
          · exact hzt))
      by_cases hyx : y = x
      · subst hyx
        rw [Subst.app_comp, Subst.app_erase_self, Subst.app_upd_self]
        show v = (σ.upd y v).app y
        rw [Subst.app_upd_self]
      · rw [Subst.app_comp, Subst.app_erase_ne _ hyx, Subst.app_upd_ne _ hyx, Subst.app_comp]
        refine Term.subst_congr _ (fun z hz => ?_)
        have hzx : z ≠ x := by
          intro e
          subst e
          cases hθ : θ y with
          | none =>
            rw [Subst.app, hθ] at hz
            simp [Term.vars] at hz
            exact hyx hz.symm
          | some t =>
            rw [Subst.app, hθ] at hz
            exact hap z List.mem_cons_self y t hθ hz
        exact (Subst.app_upd_ne _ hzx).symm
  | .neg q ū G, _, σ, θ, h, hap => by
    cases h with
    | neg hn hG =>
      refine .neg ?_ (DerivesN.subst G hG hap)
      obtain ⟨hn₁, hn₂⟩ := hn
      rw [← Term.substL_comp] at hn₁ hn₂
      exact ⟨hn₁, hn₂⟩
  | .agg k d zs p ū G, _, σ, θ, h, hap => by
    cases h with
    | agg ha hG =>
      exact .agg (Program.AggHolds.subst (fun y hy => hap y (List.mem_append_left _ hy)) ha)
        (DerivesN.subst G hG (fun y hy => hap y (List.mem_append_right _ hy)))

/-- The converse of `Holds.thread`: a goal threaded before another holds when both do,
where the binders of the first are apart from the second; the sizes add. -/
theorem DerivesN.thread : ∀ (A : Goal) {m n : Nat} {σ : Subst} {B : Goal},
    DerivesN P cls W m σ A → DerivesN P cls W n σ B → (∀ y, y ∈ A.bv → y ∉ B.vars) →
    DerivesN P cls W (m + n) σ (A ▹ₚ B)
  | .nil, _, _, _, _, hA, hB, _ => by cases hA; simpa [Goal.thread] using hB
  | .unify t₁ t₂ A, _, n, σ, B, hA, hB, hap => by
    cases hA with
    | @unify m _ _ _ _ he h' =>
      have := DerivesN.unify he (DerivesN.thread A h' hB hap)
      rwa [show m + n + 1 = m + 1 + n by omega] at this
  | .call (.builtin b) ū A, _, n, σ, B, hA, hB, hap => by
    cases hA with
    | @builtin m _ _ _ _ _ hb hc h' =>
      have := DerivesN.builtin hb hc (DerivesN.thread A h' hB hap)
      rwa [show m + n + ū.length + 1 = m + ū.length + 1 + n by omega] at this
  | .call (.user p) ū A, _, n, σ, B, hA, hB, hap => by
    cases hA with
    | @call m₁ m₂ _ _ _ _ _ σb hcs hlen hpar hbody h' =>
      have := DerivesN.call σb hcs hlen hpar hbody (DerivesN.thread A h' hB hap)
      rwa [show m₁ + (m₂ + n) + 1 = m₁ + m₂ + 1 + n by omega] at this
  | .ex x τ A, _, n, σ, B, hA, hB, hap => by
    cases hA with
    | @ex m _ _ _ _ v hv h' =>
      have hB' : DerivesN P cls W n (σ.upd x v) B := hB.congr (fun y hy => by
        have hyx : y ≠ x := fun e => hap x List.mem_cons_self (e ▸ hy)
        exact (Subst.app_upd_ne _ hyx).symm)
      have := DerivesN.ex v hv (DerivesN.thread A h' hB' (fun y hy => hap y (List.mem_cons_of_mem _ hy)))
      rwa [show m + n + 1 = m + 1 + n by omega] at this
  | .neg q ū A, _, n, σ, B, hA, hB, hap => by
    cases hA with
    | @neg m _ _ _ _ hn h' =>
      have := DerivesN.neg hn (DerivesN.thread A h' hB hap)
      rwa [show m + n + 1 = m + 1 + n by omega] at this
  | .agg k d zs p ū A, _, n, σ, B, hA, hB, hap => by
    cases hA with
    | @agg m _ _ _ _ _ _ _ ha h' =>
      have := DerivesN.agg ha (DerivesN.thread A h' hB (fun y hy => hap y (List.mem_append_right _ hy)))
      rwa [show m + n + 2 = m + 2 + n by omega] at this

/-- The converse of `Holds.eqs`: the equations that S-BUILTIN puts in front hold when
the outputs are the completion; one step each. -/
theorem DerivesN.eqs {n : Nat} {σ : Subst} {G : Goal} : ∀ (ts ws : List Term),
    ts.length = ws.length → Term.substL σ ts = Term.substL σ ws → DerivesN P cls W n σ G →
    DerivesN P cls W (n + ts.length) σ (Goal.eqs ts ws G)
  | [], [], _, _, h => h
  | t :: ts, w :: ws, e, he, h => by
    simp only [Term.substL, List.cons.injEq] at he
    have := DerivesN.unify he.1 (DerivesN.eqs ts ws (by simpa using e) he.2 h)
    show DerivesN P cls W (n + (ts.length + 1)) σ (.unify t w (Goal.eqs ts ws G))
    rwa [← Nat.add_assoc]
  | [], _ :: _, e, _, _ => by simp at e
  | _ :: _, [], e, _, _ => by simp at e

/-- Renaming the variables of a goal: a derivation of the goal is one of the renamed
goal, under an environment that gives each renamed variable the value of the variable.
The converse of `Derives.pull`, with the size kept. -/
theorem DerivesN.ren (ρ : Ren) : ∀ {G : Goal} {n : Nat} {σ σ₂ : Subst},
    (∀ x, σ₂.app (ρ.f x) = σ.app x) → DerivesN P cls W n σ G →
    DerivesN P cls W n σ₂ (G.ren ρ Ren.id)
  | .nil, _, _, _, _, h => by cases h; exact .nil
  | .unify t₁ t₂ G, _, σ, σ₂, hσ, h => by
    cases h with
    | unify he hg =>
      have hp : ∀ t : Term, (t.ren ρ Ren.id).subst σ₂ = t.subst σ := fun t => by
        rw [Term.ren_subst_pull]
        exact Term.subst_congr t (fun x _ => hσ x)
      simp only [Goal.ren]
      refine .unify ?_ (DerivesN.ren ρ hσ hg)
      rw [hp, hp]
      exact he
  | .ex x τ G, _, σ, σ₂, hσ, h => by
    cases h with
    | ex v hv hg =>
      simp only [Goal.ren]
      refine .ex v hv (DerivesN.ren ρ (σ := σ.upd x v) (fun y => ?_) hg)
      by_cases e : y = x
      · subst e; rw [Subst.app_upd_self, Subst.app_upd_self]
      · have hne : ρ.f y ≠ ρ.f x := fun h => e (ρ.f_inj h)
        rw [Subst.app_upd_ne _ hne, Subst.app_upd_ne _ e, hσ y]
  | .call (.builtin b) ū G, _, σ, σ₂, hσ, h => by
    cases h with
    | builtin hb hc hg =>
      have hū : Term.substL σ₂ (ū.map (Term.ren ρ Ren.id)) = Term.substL σ ū := by
        rw [Term.substL_map_ren_pull]
        exact Term.substL_congr ū (fun x _ => hσ x)
      have := DerivesN.builtin (P := P) (cls := cls) (W := W) (ū := ū.map (Term.ren ρ Ren.id))
        hb (by rw [hū]; exact hc) (DerivesN.ren ρ hσ hg)
      rw [List.length_map] at this
      simpa only [Goal.ren] using this
  | .call (.user p) ū G, _, σ, σ₂, hσ, h => by
    cases h with
    | @call m n _ _ _ _ c σb hc hlen hpar hbody hg =>
      simp only [Goal.ren]
      refine .call σb hc (by rw [hlen, List.length_map]) (fun y hy => ?_) hbody
        (DerivesN.ren ρ hσ hg)
      obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hy
      rw [Subst.zip_map] at hu'
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hu'
      have hz : Subst.zip c.1 (ū.map (Term.ren ρ Ren.id)) y = some (u.ren ρ Ren.id) := by
        rw [Subst.zip_map, hu]; rfl
      rw [hpar y (by rw [hu]; simp), Subst.app_of_some hz, Subst.app_of_some hu,
        Term.ren_subst_pull]
      exact Term.subst_congr u (fun x _ => (hσ x).symm)
  | .neg q ū G, _, σ, σ₂, hσ, h => by
    cases h with
    | neg hn hg =>
      have hū : Term.substL σ₂ (ū.map (Term.ren ρ Ren.id)) = Term.substL σ ū := by
        rw [Term.substL_map_ren_pull]
        exact Term.substL_congr ū (fun x _ => hσ x)
      simp only [Goal.ren]
      exact .neg (by rw [Program.NegHolds, hū]; exact hn) (DerivesN.ren ρ hσ hg)
  | .agg k d zs p ū G, _, σ, σ₂, hσ, h => by
    cases h with
    | agg ha hg =>
      have hp : ∀ x, σ.app x = (Subst.pull ρ σ₂).app x := fun x => by
        show σ.app x = σ₂.app (ρ.f x)
        rw [hσ x]
      simp only [Goal.ren]
      exact .agg (Program.AggHolds.to_ren ρ (ha.congr (fun x _ => hp x) (fun x _ _ => hp x)))
        (DerivesN.ren ρ hσ hg)


/-! ### Goals: binders, free variables, threading -/

theorem Goal.bv_sub_vars : ∀ (G : Goal) (y : Var), y ∈ G.bv → y ∈ G.vars
  | .nil, _, h => by simp [Goal.bv] at h
  | .unify _ _ G, y, h => Goal.mem_vars_unify.2 (Or.inr (Or.inr (Goal.bv_sub_vars G y h)))
  | .call _ _ G, y, h => Goal.mem_vars_call.2 (Or.inr (Goal.bv_sub_vars G y h))
  | .ex x _ G, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Goal.mem_vars_ex.2 (Or.inl rfl)
    · exact Goal.mem_vars_ex.2 (Or.inr (Goal.bv_sub_vars G y h))
  | .neg _ _ G, y, h => Goal.mem_vars_neg.2 (Or.inr (Goal.bv_sub_vars G y h))
  | .agg _ _ zs _ _ G, y, h => by
    have h' : y ∈ zs.map Prod.fst ++ G.bv := h
    rcases List.mem_append.1 h' with hz | h
    · exact Goal.mem_vars_agg.2 (Or.inr (Or.inl hz))
    · exact Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inr (Goal.bv_sub_vars G y h))))

theorem Goal.fv_sub_vars : ∀ (G : Goal) (y : Var), y ∈ G.fv → y ∈ G.vars
  | .nil, _, h => by simp [Goal.fv] at h
  | .unify t₁ t₂ G, y, h => by
    simp only [Goal.fv, List.mem_append] at h
    rcases h with (h | h) | h
    · exact Goal.mem_vars_unify.2 (Or.inl h)
    · exact Goal.mem_vars_unify.2 (Or.inr (Or.inl h))
    · exact Goal.mem_vars_unify.2 (Or.inr (Or.inr (Goal.fv_sub_vars G y h)))
  | .call _ ū G, y, h => by
    simp only [Goal.fv, List.mem_append] at h
    rcases h with h | h
    · exact Goal.mem_vars_call.2 (Or.inl h)
    · exact Goal.mem_vars_call.2 (Or.inr (Goal.fv_sub_vars G y h))
  | .ex x _ G, y, h => by
    simp only [Goal.fv, List.mem_filter] at h
    exact Goal.mem_vars_ex.2 (Or.inr (Goal.fv_sub_vars G y h.1))
  | .neg _ ū G, y, h => by
    simp only [Goal.fv, List.mem_append] at h
    rcases h with h | h
    · exact Goal.mem_vars_neg.2 (Or.inl h)
    · exact Goal.mem_vars_neg.2 (Or.inr (Goal.fv_sub_vars G y h))
  | .agg _ d zs _ ū G, y, h => by
    simp only [Goal.fv, List.mem_append, List.mem_filter] at h
    rcases h with (h | ⟨h, _⟩) | h
    · exact Goal.mem_vars_agg.2 (Or.inl h)
    · exact Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inl h)))
    · exact Goal.mem_vars_agg.2 (Or.inr (Or.inr (Or.inr (Goal.fv_sub_vars G y h))))

theorem Goal.bv_thread : ∀ (A B : Goal) (y : Var), y ∈ (A ▹ₚ B).bv → y ∈ A.bv ∨ y ∈ B.bv
  | .nil, _, _, h => Or.inr h
  | .unify _ _ A, B, y, h => Goal.bv_thread A B y h
  | .call _ _ A, B, y, h => Goal.bv_thread A B y h
  | .ex x _ A, B, y, h => by
    simp only [Goal.thread, Goal.bv] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl List.mem_cons_self
    · rcases Goal.bv_thread A B y h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
  | .neg _ _ A, B, y, h => Goal.bv_thread A B y h
  | .agg _ _ zs _ _ A, B, y, h => by
    have h' : y ∈ zs.map Prod.fst ++ (A ▹ₚ B).bv := h
    show y ∈ zs.map Prod.fst ++ A.bv ∨ y ∈ B.bv
    rcases List.mem_append.1 h' with hz | h
    · exact Or.inl (List.mem_append_left _ hz)
    · rcases Goal.bv_thread A B y h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h

theorem Ctx.markEq_none {Γ : Ctx} {t₁ t₂ : Term} {y : Var} :
    (Γ.markEq t₁ t₂) y = none ↔ Γ y = none := by
  unfold Ctx.markEq
  split
  · exact Ctx.mark_eq_none
  · exact Iff.rfl

/-- The free variables of a typed goal are in its context. -/
theorem PTyped.fv_dom {D : Decls} {Δ : NCtx} {O : VSet} {Γ : Ctx} {G : Goal}
    (h : PTyped D Δ O Γ G) : ∀ x, x ∈ G.fv → Γ x ≠ none := by
  induction h with
  | nil _ => intro x hx; simp [Goal.fv] at hx
  | @unify O Γ t₁ t₂ τ G h₁ h₂ _ ih =>
    intro x hx
    simp only [Goal.fv, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact h₁.vars_dom x hx
    · exact h₂.vars_dom x hx
    · exact fun e => ih x hx (Ctx.markEq_none.mpr e)
  | @call O Γ Γ₁ p ū G hq _ ih =>
    intro x hx
    simp only [Goal.fv, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Query.vars_dom hq x hx
    · obtain ⟨_, _, _, rfl⟩ := hq
      exact fun e => ih x hx (Ctx.mark_eq_none.mpr e)
  | @ex O Γ x τ G _ _ ih =>
    intro y hy
    simp only [Goal.fv, List.mem_filter, decide_eq_true_eq] at hy
    exact fun e => ih y hy.1 (by simp [Ctx.ext, hy.2, e])
  | @neg O Γ Γ₁ p ū G hq _ _ ih =>
    intro x hx
    simp only [Goal.fv, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Query.vars_dom hq x hx
    · exact ih x hx
  | @agg O Γ Γ₁ k d zs p ū G τ _ _ _ hgr _ _ hd _ ih =>
    intro x hx
    simp only [Goal.fv, List.mem_append, List.mem_filter] at hx
    rcases hx with (hx | ⟨hx, hn⟩) | hx
    · exact hd.vars_dom x hx
    · obtain ⟨τ', hτ'⟩ := Ctx.isG_iff.mp (hgr x hx (of_decide_eq_true hn))
      rw [hτ']; exact Option.some_ne_none _
    · exact fun e => ih x hx (Ctx.mark_eq_none.mpr e)

theorem VariantList.mem_rev {σ : Inst} : ∀ {cs cs₀ : List (List Var × Goal)},
    VariantList σ cs cs₀ → ∀ c₀, c₀ ∈ cs₀ →
      ∃ c, c ∈ cs ∧ ∃ ρ : Ren, c = (c₀.1.map ρ.f, (c₀.2.ren ρ Ren.id).tsubst σ)
  | [], [], _, _, h => by cases h
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | c :: cs, c₁ :: cs₀, h, c₀, hc₀ => by
    rcases List.mem_cons.1 hc₀ with rfl | hc₀
    · obtain ⟨ρ, e⟩ := h.1
      exact ⟨c, List.mem_cons_self, ρ, e⟩
    · obtain ⟨c', hc', hr⟩ := VariantList.mem_rev h.2 c₀ hc₀
      exact ⟨c', List.mem_cons_of_mem _ hc', hr⟩

theorem Term.substL_of_ground {θ : Subst} {ts : List Term} (h : ∀ x, x ∉ Term.varsL ts) :
    Term.substL θ ts = ts := by
  rw [Term.substL_congr (θ' := Subst.empty) ts (fun x hx => absurd hx (h x)), Term.substL_empty]

theorem pick_length_le {α : Type} (m : IO) : ∀ (ms : List IO) (as : List α),
    (pick m ms as).length ≤ as.length
  | [], _ => by simp [pick]
  | _ :: _, [] => by simp [pick]
  | m' :: ms, a :: as => by
    simp only [pick]
    split
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (pick_length_le m ms as)
    · exact Nat.le_succ_of_le (pick_length_le m ms as)


/-! ### The lifting step -/

/-- **The lifting step of Theorem 5(b)** (§4.3, *Completeness by lifting*). From a branch
of the search tree whose goal has a ground proof of size `n` under `δ`, a path leads to a
success leaf whose first component is the branch's under `δ`. By strong induction on `n`,
by cases on the goal: S-UNIFY with the mgu, which the ground proof factors through;
S-EXISTS with a fresh variable that takes the witness; S-CALL on the variant of the clause
that the proof used, whose proof is the callee's threaded before the rest's; S-BUILTIN
on the completion the proof gives, then its equations; S-NOT and S-AGG on the outcome the
program gives, which `hneg` and `hagg` say is the exhausted one.

The ground proof is over a program `P'` with the declarations and built-ins of `P` that may
decide negated calls and aggregates otherwise. With `P' = P` this is `lift`; with the
outcomes read in an interpretation it gives completeness for the perfect model
(`Theorem5Perfect.lean`), where `hneg` and `hagg` hold at every node that is not
divergent. -/
theorem liftWith (hP : P.OkC cls) (hI : P.InterpGround)
    (hcv : ∀ p cs, P.predVariants p cs → clauseVariants P.D cls p cs) (hve : VariantsExist P)
    {P' : Program} (hD : P'.D = P.D) (hint : P'.interp = P.interp)
    {Δ : NCtx} {τs : List Ty} {root : HBranch} (hroot : WellModedH P.D Δ τs root)
    (hneg : ∀ {Γ Γ₁ : Ctx} {r : List Term} {h : List (Term × Ty)} {q : PredSym}
      {ū : List Term} {G : Goal} {δ : Subst}, Star (HChild P) root (r, h, .neg q ū G) →
      Query P.D Δ Γ q ū Γ₁ → Term.varsL ū = [] → P'.NegHolds δ q ū →
      P.negates q ū = .exhausted)
    (hagg : ∀ {Γ Γ₁ : Ctx} {r : List Term} {h : List (Term × Ty)} {k : AggKind} {d : Term}
      {zs : List (Var × Ty)} {q : PredSym} {ū : List Term} {G : Goal} {δ : Subst},
      Star (HChild P) root (r, h, .agg k d zs q ū G) → Query P.D Δ (Γ.extL zs) q ū Γ₁ →
      (zs.map Prod.fst).Nodup → (∀ z, z ∈ zs → Γ z.1 = none) → (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
      (∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst) →
      P'.AggHolds δ k d zs q ū → ∃ S, P.collects q (canonAtom (zs.map Prod.fst) ū)
        zs.length = .exhausted S ∧ P.aggregate k S = some (d.subst δ)) :
    ∀ (n : Nat) (r : List Term) (h : List (Term × Ty)) (G : Goal) (δ : Subst),
      Star (HChild P) root (r, h, G) → DerivesN P' cls (WVal P Δ) n δ G →
      ∃ b', Star (HChild P) (r, h, G) b' ∧ b'.2.2 = .nil ∧ b'.1 = Term.substL δ r := by
  have hC : P'.Completes = P.Completes := by
    funext b sch vin wout
    simp only [Program.Completes, hint]
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro r h G δ hpath hd
  have hwm : WellModedH P.D Δ τs (r, h, G) := lemma5_e1' hP.ok hroot hpath
  cases G with
  | nil =>
    exact ⟨(r, h, .nil), .refl, rfl, (Term.substL_of_ground (lemma5_e2 hwm).1).symm⟩
  | unify t₁ t₂ G' =>
    cases hd with
    | @unify n' _ _ _ _ he hg =>
      have hu : Term.substL δ [t₁] = Term.substL δ [t₂] := by simp only [Term.substL]; rw [he]
      obtain ⟨η, hη⟩ := mguExists t₁ t₂ ⟨δ, hu⟩
      have hfac : ∀ x, (η.app x).subst δ = δ.app x := hη.mg δ hu
      obtain ⟨O, Γ, _, ht, _, _⟩ := hwm
      cases ht with
      | unify hty₁ hty₂ ht' =>
        have hd' : DerivesN P' cls (WVal P Δ) n' δ (G'.subst η) := by
          refine DerivesN.subst G' (hg.congr (fun x _ => by rw [Subst.app_comp, hfac]))
            (fun y hy z t hzt hyt => ?_)
          have hfresh : Γ y = none := Ctx.markEq_none.mp (ht'.bv_fresh y hy)
          rcases (hη.rng z t hzt y hyt).1 with hy' | hy'
          · simp only [Term.varsL, List.append_nil] at hy'
            exact hty₁.vars_dom y hy' hfresh
          · simp only [Term.varsL, List.append_nil] at hy'
            exact hty₂.vars_dom y hy' hfresh
        have hstep : HChild P (r, h, .unify t₁ t₂ G') (Term.substL η r, substH η h, G'.subst η) :=
          HChild.unify hη
        obtain ⟨b', hp', hnil, hr'⟩ :=
          ih n' (by omega) _ _ _ δ (hpath.tail hstep) hd'
        refine ⟨b', Star.head hstep hp', hnil, ?_⟩
        rw [hr', Term.substL_comp]
        exact Term.substL_congr r (fun x _ => by rw [Subst.app_comp, hfac])
  | ex x τ G' =>
    cases hd with
    | @ex n' _ _ _ _ v hv hg =>
      obtain ⟨x', hx'⟩ :=
        exists_fresh (Term.varsL r ++ Term.varsL (h.map Prod.fst) ++ [x] ++ G'.vars)
      simp only [List.mem_append, List.mem_singleton, not_or] at hx'
      obtain ⟨⟨⟨hxr, hxh⟩, hxx⟩, hxG⟩ := hx'
      have hstep : HChild P (r, h, .ex x τ G')
          (r, h ++ [(.var x', τ)], G'.subst (Subst.single x (.var x'))) :=
        HChild.ex hxr hxh hxx hxG
      have hd' : DerivesN P' cls (WVal P Δ) n' (δ.upd x' v)
          (G'.subst (Subst.single x (.var x'))) := by
        refine DerivesN.subst G' (hg.congr (fun z hz => ?_)) (fun y hy z t hzt hyt => ?_)
        · rw [Subst.app_comp]
          by_cases e : z = x
          · rw [e, Subst.app_upd_self]
            simp [Subst.single, Subst.app, Term.subst, Subst.upd]
          · have hzx' : z ≠ x' := fun hz' => hxG (hz' ▸ hz)
            rw [Subst.app_upd_ne _ e]
            simp [Subst.single, Subst.app, Term.subst, Subst.upd, e, hzx']
        · simp only [Subst.single] at hzt
          split at hzt
          · cases hzt
            simp only [Term.vars, List.mem_singleton] at hyt
            subst hyt
            exact hxG (Goal.bv_sub_vars G' _ hy)
          · cases hzt
      obtain ⟨b', hp', hnil, hr'⟩ :=
        ih n' (by omega) _ _ _ (δ.upd x' v) (hpath.tail hstep) hd'
      refine ⟨b', Star.head hstep hp', hnil, ?_⟩
      rw [hr']
      exact Term.substL_congr r (fun z hz => Subst.app_upd_ne _ (fun e => hxr (e ▸ hz)))
  | call p ū G' =>
    cases p with
    | builtin bsym =>
      cases hd with
      | @builtin n' _ _ _ _ sch hb hc hg =>
        rw [hD] at hb
        rw [hC] at hc
        obtain ⟨sch', hsch', hin⟩ := WM.builtin_values hwm
        rw [hb] at hsch'
        cases hsch'
        have hin' : pick .inp sch.modes (Term.substL δ ū) = pick .inp sch.modes ū := by
          rw [pick_substL]
          exact Term.substL_of_ground (fun x hx => by rw [hin] at hx; cases hx)
        obtain ⟨wout, hwdef⟩ : ∃ w, w = pick .out sch.modes (Term.substL δ ū) := ⟨_, rfl⟩
        have hw : wout ∈ P.completions bsym (pick .inp sch.modes ū) := by
          refine ((hP.builtins bsym sch hb).complete _ _).mpr ?_
          rw [← hin', hwdef]
          exact hc
        have hstep : HChild P (r, h, .call (.builtin bsym) ū G')
            (r, h, Goal.eqs (pick .out sch.modes ū) wout G') := HChild.builtin hb hin hw
        have hground : Term.varsL wout = [] := completions_ground hP.builtins hI hb hw
        have hd' := DerivesN.eqs (P := P') (cls := cls) (W := WVal P Δ) (σ := δ) (G := G')
          (pick .out sch.modes ū) wout
          (by rw [hwdef]; exact pick_length _ _ _ _ (Term.length_substL δ ū).symm)
          (by rw [Term.substL_of_ground (ts := wout) (fun x hx => by rw [hground] at hx; cases hx),
                hwdef, pick_substL]) hg
        obtain ⟨b', hp', hnil, hr'⟩ :=
          ih _ (by have := pick_length_le .out sch.modes ū; omega) _ _ _ δ (hpath.tail hstep) hd'
        exact ⟨b', Star.head hstep hp', hnil, hr'⟩
    | user p =>
      cases hd with
      | @call m n' _ _ _ _ c₀ σ' hc₀ hlen₀ hpar hbody hg =>
        obtain ⟨O, Γ, _, ht, _, _⟩ := hwm
        cases ht with
        | call hq ht' =>
          have hqd := Query.vars_dom hq
          obtain ⟨sig, hps, _, rfl⟩ := hq
          obtain ⟨cs, hpv, happ⟩ := hve p sig hps
            (Term.varsL r ++ Term.varsL (h.map Prod.fst) ++ Term.varsL ū ++ G'.vars)
          obtain ⟨_, _, hvl⟩ := hcv p cs hpv
          obtain ⟨cv, hc, ρ, rfl⟩ := hvl.mem_rev c₀ hc₀
          have hstep := HChild.call (r := r) (h := h) (G := G') hpv happ hc
          have hl : ∀ z, z ∈ (c₀.1.map ρ.f, (c₀.2.ren ρ Ren.id).tsubst p.inst).1 ++
              ((c₀.2.ren ρ Ren.id).tsubst p.inst).vars →
              z ∉ Term.varsL r ++ Term.varsL (h.map Prod.fst) ++ Term.varsL ū ++ G'.vars :=
            happ _ hc
          obtain ⟨sigv, _, hcok⟩ := hP.ok.pureOk p cs hpv
          have hvok := hcok _ hc
          -- the callee's proof, renamed into the variant
          have hσ₂ : ∀ x, (Subst.pull ρ.inv σ').app (ρ.f x) = σ'.app x := fun x => by
            show σ'.app (ρ.g (ρ.f x)) = σ'.app x
            rw [ρ.gf]
          have h1 := DerivesN.ren ρ hσ₂ hbody
          rw [Goal.tsubst_ren] at h1
          have h2 : DerivesN P' cls (WVal P Δ) m ((Subst.zip (c₀.1.map ρ.f) ū).comp δ)
              ((c₀.2.ren ρ Ren.id).tsubst p.inst) := by
            refine h1.congr_fv (fun z hz => ?_)
            obtain ⟨⟨τz, mz⟩, hzc⟩ := Option.ne_none_iff_exists'.mp (hvok.typed.fv_dom z hz)
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (qparamCtx_mem hzc)
            obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (Subst.zip_ne_none hlen₀ hy)
            rw [hσ₂, Subst.app_comp, hpar y (Subst.zip_ne_none hlen₀ hy)]
            simp only [Subst.app, Subst.zip_ren_params, hu, Option.getD_some]
          have h3 : DerivesN P' cls (WVal P Δ) n' ((Subst.zip (c₀.1.map ρ.f) ū).comp δ) G' := by
            refine hg.congr_fv (fun z hz => ?_)
            have hzG := Goal.fv_sub_vars G' z hz
            have hnone : Subst.zip (c₀.1.map ρ.f) ū z = none := by
              cases e : Subst.zip (c₀.1.map ρ.f) ū z with
              | none => rfl
              | some _ =>
                exact absurd (List.mem_append.2 (Or.inr hzG))
                  (hl z (List.mem_append.2 (Or.inl (Subst.zip_dom _ ū z (by rw [e]; simp)))))
            rw [Subst.app_comp, Subst.app_of_none hnone]
            rfl
          have h4 := DerivesN.thread _ h2 h3 (fun y hy hyG =>
            hl y (List.mem_append.2 (Or.inr (Goal.bv_sub_vars _ y hy)))
              (List.mem_append.2 (Or.inr hyG)))
          have h5 := DerivesN.subst _ h4 (fun y hy z t hzt hyt => by
            have hyu : y ∈ Term.varsL ū := Term.mem_varsL.2 ⟨t, Subst.zip_some_mem hzt, hyt⟩
            rcases Goal.bv_thread _ _ y hy with hy | hy
            · exact hl y (List.mem_append.2 (Or.inr (Goal.bv_sub_vars _ y hy)))
                (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr hyu))))
            · exact hqd y hyu (Ctx.mark_eq_none.mp (ht'.bv_fresh y hy)))
          obtain ⟨b', hp', hnil, hr'⟩ := ih (m + n') (by omega) _ _ _ δ (hpath.tail hstep) h5
          exact ⟨b', Star.head hstep hp', hnil, hr'⟩
  -- S-NOT: the negated call is a value (p-not), and its traversal is exhausted.
  | neg q ū' G' =>
    cases hd with
    | @neg n' _ _ _ _ hn hg =>
      obtain ⟨O, Γ, hU, ht, _, _⟩ := hwm
      cases ht with
      | neg hq hgr _ =>
        have hv : Term.varsL ū' = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          obtain ⟨u, hu, hxu⟩ := Term.mem_varsL.mp hx
          rw [hU.gr_closed (hgr u hu)] at hxu
          cases hxu
        have hn₂ := hneg hpath hq hv hn
        have hstep : HChild P (r, h, .neg q ū' G') (r, h, G') := HChild.notNo hv hn₂
        obtain ⟨b', hp', hnil, hr'⟩ := ih n' (by omega) _ _ _ δ (hpath.tail hstep) hg
        exact ⟨b', Star.head hstep hp', hnil, hr'⟩
  -- S-AGG: the atom's only variables are the tuple (p-agg), its traversal is exhausted with
  -- the set of the derivation, and the equation with its value holds under `δ`.
  | agg k d zs q ū' G' =>
    cases hd with
    | @agg n' _ _ _ _ _ _ _ ha hg =>
      obtain ⟨O, Γ, hU, ht, _, _⟩ := hwm
      cases ht with
      | agg hfr hnd hq hgr htg hres _ _ =>
        have hz : ∀ x, x ∈ Term.varsL ū' → x ∈ zs.map Prod.fst := by
          intro x hx
          apply Classical.byContradiction
          intro hn
          have hgx := hgr x hx hn
          have hc := hU.gr_closed (t := .var x) (fun y hy => by
            simp only [Term.vars, List.mem_singleton] at hy; rw [hy]; exact hgx)
          simp [Term.vars] at hc
        obtain ⟨S, h₁, h₂⟩ := hagg hpath hq hnd hfr htg hz ha
        have hvg := (hP.aggTyped hq hnd hfr htg hz hres h₁ h₂).1
        have hstep : HChild P (r, h, .agg k d zs q ū' G') (r, h, .unify d (d.subst δ) G') :=
          HChild.aggVal hz h₁ h₂ hvg
        have hd' : DerivesN P' cls (WVal P Δ) (n' + 1) δ (.unify d (d.subst δ) G') :=
          .unify (Term.subst_eq_self (fun x hx => by rw [hvg] at hx; cases hx)).symm hg
        obtain ⟨b', hp', hnil, hr'⟩ := ih (n' + 1) (by omega) _ _ _ δ (hpath.tail hstep) hd'
        exact ⟨b', Star.head hstep hp', hnil, hr'⟩

/-- The lifting step with the negated calls and aggregates of the ground proof read in the
outcomes the program supplies. -/
theorem lift (hP : P.OkC cls) (hI : P.InterpGround)
    (hcv : ∀ p cs, P.predVariants p cs → clauseVariants P.D cls p cs) (hve : VariantsExist P)
    {Δ : NCtx} {τs : List Ty} {root : HBranch} (hroot : WellModedH P.D Δ τs root) :
    ∀ (n : Nat) (r : List Term) (h : List (Term × Ty)) (G : Goal) (δ : Subst),
      Star (HChild P) root (r, h, G) → DerivesN P cls (WVal P Δ) n δ G →
      ∃ b', Star (HChild P) (r, h, G) b' ∧ b'.2.2 = .nil ∧ b'.1 = Term.substL δ r :=
  liftWith hP hI hcv hve rfl rfl hroot
    (fun _ _ hv hn => by
      obtain ⟨_, hn₂⟩ := hn
      rwa [Term.substL_eq_self (fun x hx => by rw [hv] at hx; cases hx)] at hn₂)
    (fun _ _ _ _ _ hz ha => by
      obtain ⟨_, S, h₁, h₂⟩ := ha
      rw [Term.substL_eq_self (fun x hx => Subst.eraseL_mem (hz x hx))] at h₁
      exact ⟨S, h₁, h₂⟩)

/-! ### Theorem 5(b) -/

/-- A query whose instance under `γ` is in the model at its instance has a ground proof
under `γ`. -/
theorem ModelAt.query {Δ : NCtx} {p : Ref} {ū : List Term} {γ : Subst}
    (h : ModelAt P cls Δ p (Term.substL γ ū)) :
    Derives P cls (WVal P Δ) γ (.call (.user p) ū .nil) := by
  cases h with
  | @call _ _ _ _ c σ' hc hlen hpar hb _ =>
    refine .call σ' hc (by rw [hlen, Term.length_substL]) (fun y hy => ?_) hb .nil
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hy
    have hz : Subst.zip c.1 (Term.substL γ ū) y = some (u.subst γ) := by
      rw [Subst.zip_substL, hu]; rfl
    rw [hpar y (by rw [hz]; simp), Subst.app_of_some hz, Term.subst_empty, Subst.app_of_some hu]

/-- **Theorem 5(b) (Completeness).** For a well-moded query `p(ū)` and a substitution `γ`
under which it has a ground proof (for a declared `p`: `p(ū)γ` is in the model at the
instance of the query, `theorem5_b_model`), the search tree has a success leaf whose
answer is `ūγ`: an answer substitution that is `γ` on `vars(ū)`. -/
theorem theorem5_b (hP : P.OkC cls) (hI : P.InterpGround)
    (hcv : ∀ p cs, P.predVariants p cs → clauseVariants P.D cls p cs) (hve : VariantsExist P)
    {Δ : NCtx} {τs : List Ty} {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {γ : Subst}
    (hγ : Derives P cls (WVal P Δ) γ (.call p ū .nil)) :
    ∃ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū := by
  obtain ⟨n, hn⟩ := hγ.sized
  exact lift hP hI hcv hve hroot n ū h₀ _ γ .refl hn

/-- **Theorem 5(b), for a declared predicate.** -/
theorem theorem5_b_model (hP : P.OkC cls) (hI : P.InterpGround)
    (hcv : ∀ p cs, P.predVariants p cs → clauseVariants P.D cls p cs) (hve : VariantsExist P)
    {Δ : NCtx} {τs : List Ty} {p : Ref} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call (.user p) ū .nil)) {γ : Subst}
    (hγ : ModelAt P cls Δ p (Term.substL γ ū)) :
    ∃ b', Star (HChild P) (ū, h₀, .call (.user p) ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū :=
  theorem5_b hP hI hcv hve hroot hγ.query

/-- **Theorem 5(b), where S-CALL takes exactly the variants of §1.7** (`clauseVariants`):
then variants apart from any finite set exist (`variantsExist_of_clauses`), and the one
hypothesis replaces the two of `theorem5_b`. -/
theorem theorem5_b_clauses (hP : P.OkC cls) (hI : P.InterpGround)
    (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    {Δ : NCtx} {τs : List Ty} {p : PredSym} {ū : List Term} {h₀ : List (Term × Ty)}
    (hroot : WellModedH P.D Δ τs (ū, h₀, .call p ū .nil)) {γ : Subst}
    (hγ : Derives P cls (WVal P Δ) γ (.call p ū .nil)) :
    ∃ b', Star (HChild P) (ū, h₀, .call p ū .nil) b' ∧ b'.2.2 = .nil ∧
      b'.1 = Term.substL γ ū :=
  theorem5_b hP hI (fun p cs h => (hvar p cs).1 h) (variantsExist_of_clauses hvar) hroot hγ

end StreamLog
