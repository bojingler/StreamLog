/-
StreamLog v0.13.14, §3.6: **the extension of an eligible predicate, computed by rounds**.

`instsF` lists the relation instances `q[W̄]` that a query reaches, `roundF` applies the immediate-consequence operator `T_C` once to the atoms that are there
(`roundF_iff`), and `climb` goes on until a round adds nothing. That is the least fixpoint, and the perfect model at the instances of `C` (`rounds_fixpoint`, §4.2, Lemma 7(a)). As
components `C` it takes all instances of one level of the stratification together, from the lowest level on. `extF` is the whole of it, and `extF_iff` says that it is `ext(p)(V̄)`.
-/
import StreamLog.Solve

namespace StreamLog

/-- A ground atom: the predicate, and all its arguments. -/
abbrev GAtom := Sym × List Term

/-- The rows of a predicate among the atoms. -/
def rowsOf (A : List GAtom) (q : Sym) : List (List Term) := A.filterMap (fun a => if a.1 = q then some a.2 else none)

theorem mem_rowsOf {A : List GAtom} {q : Sym} {vs : List Term} : vs ∈ rowsOf A q ↔ (q, vs) ∈ A := by
  unfold rowsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨q', vs'⟩, h, e⟩
    dsimp only at e
    split at e
    · rename_i hq; cases e; rw [← hq]; exact h
    · cases e
  · exact fun h => ⟨_, h, by simp⟩

/-! ### The instances that are reached -/

/-- The atoms of a goal, in calls, negated calls and aggregates. -/
def Goal.atoms : Goal → List (Ref × List Term)
  | .nil => []
  | .unify _ _ G => G.atoms
  | .ex _ _ G => G.atoms
  | .call (.user r) ū G => (r, ū) :: G.atoms
  | .call (.builtin _) _ G => G.atoms
  | .neg (.user r) ū G => (r, ū) :: G.atoms
  | .neg (.builtin _) _ G => G.atoms
  | .agg _ _ _ (.user r) ū G => (r, ū) :: G.atoms
  | .agg _ _ _ (.builtin _) _ G => G.atoms

theorem Goal.mem_atoms : ∀ {G : Goal} {r : Ref} {ū : List Term}, (r, ū) ∈ G.atoms ↔ G.Atom r ū
  | .nil, _, _ => by simp [Goal.atoms, Goal.Atom]
  | .unify _ _ G, _, _ => by simp only [Goal.atoms, Goal.Atom]; exact Goal.mem_atoms
  | .ex _ _ G, _, _ => by simp only [Goal.atoms, Goal.Atom]; exact Goal.mem_atoms
  | .call q _ G, _, _ | .neg q _ G, _, _ | .agg _ _ _ q _ G, _, _ => by
    cases q with
    | user r => simp only [Goal.atoms, Goal.Atom, List.mem_cons, Prod.mk.injEq, PredSym.user.injEq, Goal.mem_atoms (G := G)]
                exact or_congr_left ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    | builtin b => simp [Goal.atoms, Goal.Atom, Goal.mem_atoms (G := G)]

/-- The instances that `x` uses. -/
def usesF (P : Program) (cls : Sym → List (List Var × Goal)) (x : RInst) : List RInst :=
  match P.D.predSig x.1 with
  | some sig => (cls x.1).flatMap (fun c => c.2.atoms.map (fun a =>
      (a.1.sym, P.D.relArgs a.1.sym (Term.substL (Subst.zip (relParams sig c.1) x.2) a.2))))
  | none => []

theorem usesF_iff {P : Program} {cls : Sym → List (List Var × Goal)} {x y : RInst} : y ∈ usesF P cls x ↔ Uses P cls x y := by
  unfold usesF Uses
  constructor
  · intro h
    split at h
    · rename_i sig hsig
      obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨r, ū⟩, ha, rfl⟩ := List.mem_map.mp h
      exact ⟨sig, c, r, ū, hsig, hc, Goal.mem_atoms.mp ha, rfl, rfl⟩
    · cases h
  · rintro ⟨sig, c, r, ū, hsig, hc, ha, h₁, h₂⟩
    rw [hsig]
    refine List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨(r, ū), Goal.mem_atoms.mpr ha, ?_⟩⟩
    obtain ⟨y₁, y₂⟩ := y
    simp only at h₁ h₂
    rw [h₁, h₂]

/-- Follows the uses until nothing new comes, at most so many times. -/
def closeF (P : Program) (cls : Sym → List (List Var × Goal)) : Nat → List RInst → Option (List RInst)
  | 0, _ => none
  | n + 1, xs =>
    let new := (xs.flatMap (usesF P cls)).filter (fun y => y ∉ xs)
    if new = [] then some xs else closeF P cls n (xs ++ new.eraseDups)

theorem closeF_sound {P : Program} {cls : Sym → List (List Var × Goal)} {r : RInst} : ∀ (n : Nat) (xs ys : List RInst),
    (∀ x, x ∈ xs → Insts P cls r x) → closeF P cls n xs = some ys →
      (∀ y, y ∈ ys → Insts P cls r y) ∧ (∀ x, x ∈ xs → x ∈ ys) ∧ ∀ x y, x ∈ ys → Uses P cls x y → y ∈ ys
  | 0, _, _, _, h => by cases h
  | n + 1, xs, ys, hxs, h => by
    unfold closeF at h
    dsimp only at h
    split at h
    · rename_i hnew
      cases h
      refine ⟨hxs, fun _ h => h, fun x y hx hU => ?_⟩
      have := List.filter_eq_nil_iff.mp hnew y (List.mem_flatMap.mpr ⟨x, hx, usesF_iff.mpr hU⟩)
      simpa using this
    · obtain ⟨h₁, h₂, h₃⟩ := closeF_sound n _ ys (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hxs x hx
        · have hx := (List.mem_filter.mp (List.mem_eraseDups.mp hx)).1
          obtain ⟨z, hz, hU⟩ := List.mem_flatMap.mp hx
          exact (hxs z hz).tail (usesF_iff.mp hU)) h
      exact ⟨h₁, fun x hx => h₂ x (List.mem_append_left _ hx), h₃⟩

/-! ### One round -/

/-- The atoms that the clause `c` gives at the instance `x`. -/
def clauseF (P : Program) (rows low : Sym → List (List Term)) (x : RInst) (sig : List (IO × Ty)) (c : List Var × Goal) :
    Option (List GAtom) :=
  (solve P rows low c.2 c.1 ((relParams sig c.1).zip x.2)).bind (allOf (fun e' =>
    match valsOf e' c.1 with
    | some vs =>
      if valueTyL P.D vs (sig.map Prod.snd) ∧ vs.length = sig.length ∧ P.D.relArgs x.1 vs = x.2 then some [(x.1, vs)] else none
    | none => none))

/-- The atoms that follow at the instances `cs` from those that are there. -/
def roundF (P : Program) (cls : Sym → List (List Var × Goal)) (cs : List RInst) (low cur : List GAtom) : Option (List GAtom) :=
  (allOf (fun x => match P.D.predSig x.1 with
    | some sig => allOf (clauseF P (rowsOf (low ++ cur)) (rowsOf low) x sig) (cls x.1)
    | none => none) cs).map List.eraseDups

theorem lookup_zip_map {σ : Subst} : ∀ {ys : List Var} {W : List Term}, ys.map σ.app = W → Agrees (ys.zip W) σ
  | [], W, h => by intro x v hx; simp at hx
  | y :: ys, W, h => by
    subst h
    intro x v hx
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons] at hx
    by_cases hxy : x = y
    · subst hxy; simp at hx; exact hx
    · have : (x == y) = false := by simpa using hxy
      rw [this] at hx
      exact lookup_zip_map rfl x v hx

theorem tyL_of_valueTyL {D : Decls} {Γ : Ctx} : ∀ {ts : List Term} {τs : List Ty}, ts.length = τs.length → valueTyL D ts τs = true →
    TyL D NCtx.empty Γ ts τs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | t :: ts, τ :: τs, hl, h => by
    unfold valueTyL at h
    rw [Bool.and_eq_true] at h
    exact .cons (valueTy_sound t τ h.1) (tyL_of_valueTyL (by simpa using hl) h.2)

section Round

variable {P : Program} {cls : Sym → List (List Var × Goal)} {cs : List RInst} {low cur new : List GAtom} {E I : AtomSet}

/-- **`roundF` is `T_C`**, for the component of the instances `cs`. -/
theorem roundF_iff (hB : BuiltinsOk P) (hA : P.AggSet)
    (hR : RowsOk P (rowsOf (low ++ cur)) (rowsOf low) (fun x => x ∈ cs) E I) (h : roundF P cls cs low cur = some new) (q : Sym)
    (vs : List Term) : (q, vs) ∈ new ↔ Conseq P cls (fun x => x ∈ cs) E I q vs := by
  unfold roundF at h
  obtain ⟨all, hall, rfl⟩ := of_map h
  obtain ⟨hmem, hdec⟩ := allOf_mem hall
  rw [List.mem_eraseDups, hmem]
  constructor
  · rintro ⟨x, as, hx, hf, ha⟩
    split at hf
    · rename_i sig hsig
      obtain ⟨c, bs, hc, hcl, hb⟩ := ((allOf_mem hf).1 (q, vs)).mp ha
      unfold clauseF at hcl
      obtain ⟨es, hes, hcl⟩ := Option.bind_eq_some_iff.mp hcl
      obtain ⟨e', ds, he', hd, hm⟩ := ((allOf_mem hcl).1 (q, vs)).mp hb
      split at hd
      · rename_i ws hws
        split at hd
        · rename_i hchk
          cases hd
          cases List.mem_singleton.mp hm
          obtain ⟨hty, hl, hrel⟩ := hchk
          have hinst : P.D.instOf x.1 vs = x := by unfold Decls.instOf; rw [hrel]
          refine ⟨by rw [hinst]; exact hx, sig, c, e'.sub, hsig, hc, valsOf_eq (Agrees.sub e') hws, ?_, ?_⟩
          · exact tyL_of_valueTyL (by rw [hl, List.length_map]) hty
          · exact (solve_sound hB hA hR _ _ _ _ hes e' he').2 _ (Agrees.sub e')
        · cases hd
      · cases hd
    · cases hf
  · rintro ⟨hx, sig, c, σ, hsig, hc, hv, _, hb⟩
    obtain ⟨as, has⟩ := hdec _ hx
    refine ⟨_, as, hx, has, ?_⟩
    have hsig' : P.D.predSig (P.D.instOf q vs).1 = some sig := hsig
    rw [hsig'] at has
    dsimp only at has
    obtain ⟨hm₁, hd₁⟩ := allOf_mem has
    obtain ⟨bs, hbs⟩ := hd₁ c hc
    refine (hm₁ (q, vs)).mpr ⟨c, bs, hc, hbs, ?_⟩
    unfold clauseF at hbs
    obtain ⟨es, hes, hbs⟩ := Option.bind_eq_some_iff.mp hbs
    have hag : Agrees ((relParams sig c.1).zip (P.D.instOf q vs).2) σ := by
      refine lookup_zip_map ?_
      show _ = P.D.relArgs q vs
      rw [Decls.relArgs_eq hsig, ← hv, pick_map]; rfl
    obtain ⟨e', σ', he', hag', hsame⟩ := solve_complete hB hA hR _ _ _ _ σ hes hag hb
    obtain ⟨hm₂, hd₂⟩ := allOf_mem hbs
    obtain ⟨ds, hds⟩ := hd₂ e' he'
    refine (hm₂ (q, vs)).mpr ⟨e', ds, he', hds, ?_⟩
    split at hds
    · rename_i ws hws
      split at hds
      · cases hds
        have : ws = vs := by
          rw [← valsOf_eq hag' hws, ← hv]
          exact List.map_congr_left (fun y hy => hsame y hy)
        rw [this]; exact List.mem_singleton.mpr rfl
      · cases hds
    · cases hds

end Round

end StreamLog
