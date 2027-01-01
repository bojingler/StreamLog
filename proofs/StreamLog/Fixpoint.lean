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
def clauseF (P : Program) (cons : List Sym) (rows low : Sym → List (List Term)) (x : RInst) (sig : List (IO × Ty)) (c : List Var × Goal) :
    Option (List GAtom) :=
  (solve P cons rows low c.2 c.1 ((relParams sig c.1).zip x.2)).bind (allOf (fun e' =>
    match valsOf e' c.1 with
    | some vs =>
      if valueTyL P.D cons vs (sig.map Prod.snd) ∧ vs.length = sig.length ∧ P.D.relArgs x.1 vs = x.2 then some [(x.1, vs)] else none
    | none => none))

/-- The atoms that follow at the instances `cs` from those that are there. -/
def roundF (P : Program) (cons : List Sym) (cls : Sym → List (List Var × Goal)) (cs : List RInst) (low cur : List GAtom) : Option (List GAtom) :=
  (allOf (fun x => match P.D.predSig x.1 with
    | some sig => allOf (clauseF P cons (rowsOf (low ++ cur)) (rowsOf low) x sig) (cls x.1)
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

theorem tyL_of_valueTyL {D : Decls} {cons : List Sym} (hcons : ∀ g, D.conSig g ≠ none → g ∈ cons) {Γ : Ctx} : ∀ {ts : List Term} {τs : List Ty}, ts.length = τs.length → valueTyL D cons ts τs = true →
    TyL D NCtx.empty Γ ts τs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | t :: ts, τ :: τs, hl, h => by
    unfold valueTyL at h
    rw [Bool.and_eq_true] at h
    exact .cons (valueTy_sound hcons t τ h.1) (tyL_of_valueTyL hcons (by simpa using hl) h.2)

section Round

variable {P : Program} {cls : Sym → List (List Var × Goal)} {cs : List RInst} {low cur new : List GAtom} {E I : AtomSet}

/-- **`roundF` is `T_C`**, for the component of the instances `cs`. -/
theorem roundF_iff {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) (hB : BuiltinsOk P) (hA : P.AggSet)
    (hR : RowsOk P (rowsOf (low ++ cur)) (rowsOf low) (fun x => x ∈ cs) E I) (h : roundF P cons cls cs low cur = some new) (q : Sym)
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
          · exact tyL_of_valueTyL hcons (by rw [hl, List.length_map]) hty
          · exact (solve_sound hcons hB hA hR _ _ _ _ hes e' he').2 _ (Agrees.sub e')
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

/-! ### Rounds until nothing is new -/

/-- Round after round, until one adds nothing. -/
def climb (P : Program) (cons : List Sym) (cls : Sym → List (List Var × Goal)) (cs : List RInst) (low : List GAtom) : Nat → List GAtom → Option (List GAtom)
  | 0, _ => none
  | n + 1, cur =>
    match roundF P cons cls cs low cur with
    | some new => if new.all (fun a => decide (a ∈ cur)) then some cur else climb P cons cls cs low n new
    | none => none

/-- The levels from `L` on, `k` of them, each with what the lower ones have given. -/
def levelsF (P : Program) (cons : List Sym) (cls : Sym → List (List Var × Goal)) (lev : Sym → Nat) (xs : List RInst) (fuel : Nat) :
    Nat → Nat → List GAtom → Option (List GAtom)
  | 0, _, low => some low
  | k + 1, L, low =>
    match climb P cons cls (xs.filter (fun x => lev x.1 = L)) low fuel [] with
    | some cur => levelsF P cons cls lev xs fuel k (L + 1) (low ++ cur)
    | none => none

/-- **`ext(p)(V̄)`**, if the instances and the rounds are at most `fuel`. -/
def extF (P : Program) (cons : List Sym) (cls : Sym → List (List Var × Goal)) (lev : Sym → Nat) (fuel : Nat) (p : Sym) (V : List Term) :
    Option (List (List Term)) :=
  match closeF P cls fuel [(p, V)] with
  | some xs => (levelsF P cons cls lev xs fuel (lev p + 1) 0 []).map (fun A => (rowsOf A p).filter (fun ā => P.D.relArgs p ā = V))
  | none => none

section Climb

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {p : Sym} {cs : List RInst} {low : List GAtom} {E : AtomSet}

/-- **Where the climb ends, the atoms are those of the model** at the instances `cs`. -/
theorem climb_iff {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p) (hC : CompOk P cls ℓ p (fun x => x ∈ cs))
    (hE : EnvOk P cls ℓ (fun x => x ∈ cs) E) (hlow : ∀ q vs, (q, vs) ∈ low ↔ E q vs)
    (hsep : ∀ q vs, E q vs → ¬ P.D.instOf q vs ∈ cs) : ∀ (n k : Nat) (cur res : List GAtom),
      (∀ q vs, (q, vs) ∈ cur ↔ rounds P cls (fun x => x ∈ cs) E k q vs) → climb P cons cls cs low n cur = some res →
      ∀ q vs, (q, vs) ∈ res ↔ P.D.instOf q vs ∈ cs ∧ modelSet P cls ℓ q vs
  | 0, _, _, _, _, h => by cases h
  | n + 1, k, cur, res, hcur, h => by
    unfold climb at h
    split at h
    · rename_i new hnew
      have hin : ∀ q vs, rounds P cls (fun x => x ∈ cs) E k q vs → P.D.instOf q vs ∈ cs := by
        intro q vs hr
        cases k with
        | zero => exact hr.elim
        | succ k => exact hr.1
      have hR : RowsOk P (rowsOf (low ++ cur)) (rowsOf low) (fun x => x ∈ cs) E (rounds P cls (fun x => x ∈ cs) E k) := by
        refine ⟨fun q vs => mem_rowsOf.trans (hlow q vs), fun q vs => ?_⟩
        rw [mem_rowsOf, List.mem_append, hlow q vs, hcur q vs]
        constructor
        · rintro (h | h)
          · exact .inr ⟨hsep q vs h, h⟩
          · exact .inl ⟨hin q vs h, h⟩
        · rintro (h | h)
          · exact .inr h.2
          · exact .inl h.2
      have hnext : ∀ q vs, (q, vs) ∈ new ↔ rounds P cls (fun x => x ∈ cs) E (k + 1) q vs :=
        roundF_iff hcons hP.builtins hP.aggSet hR hnew
      split at h
      · rename_i hall
        cases h
        have hstop : ∀ q vs, rounds P cls (fun x => x ∈ cs) E (k + 1) q vs → rounds P cls (fun x => x ∈ cs) E k q vs := by
          intro q vs hr
          have := List.all_eq_true.mp hall (q, vs) ((hnext q vs).mpr hr)
          exact (hcur q vs).mp (by simpa using this)
        exact fun q vs => (hcur q vs).trans (rounds_fixpoint hP he hC hE hstop q vs)
      · exact climb_iff hcons hP he hC hE hlow hsep n (k + 1) new res hnext h
    · cases h

/-- **Level by level, the atoms of the model** at the instances `xs`. -/
theorem levelsF_iff {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p) {r : RInst} (hr : r.Good P cls p) {xs : List RInst}
    (hxs : ∀ x, x ∈ xs → Insts P cls r x) (hcl : ∀ x y, x ∈ xs → Uses P cls x y → y ∈ xs) {fuel : Nat} :
    ∀ (k L : Nat) (low res : List GAtom),
      (∀ q vs, (q, vs) ∈ low ↔ (P.D.instOf q vs ∈ xs ∧ ℓ q < L) ∧ modelSet P cls ℓ q vs) →
      levelsF P cons cls ℓ xs fuel k L low = some res →
      ∀ q vs, (q, vs) ∈ res ↔ (P.D.instOf q vs ∈ xs ∧ ℓ q < L + k) ∧ modelSet P cls ℓ q vs
  | 0, L, low, res, hlow, h => by cases h; exact hlow
  | k + 1, L, low, res, hlow, h => by
    unfold levelsF at h
    split at h
    · rename_i cur hcur
      have hmem : ∀ x, x ∈ xs.filter (fun x => ℓ x.1 = L) ↔ x ∈ xs ∧ ℓ x.1 = L := fun x => by
        rw [List.mem_filter, decide_eq_true_eq]
      have hC : CompOk P cls ℓ p (fun x => x ∈ xs.filter (fun x => ℓ x.1 = L)) :=
        ⟨fun x hx => Insts.good hP he hr (hxs x ((hmem x).mp hx).1),
         fun x y hx hy => by rw [((hmem x).mp hx).2, ((hmem y).mp hy).2]; exact Nat.le_refl _⟩
      have hE : EnvOk P cls ℓ (fun x => x ∈ xs.filter (fun x => ℓ x.1 = L)) (fun q vs => (q, vs) ∈ low) := by
        intro x q vs hx hU hn
        obtain ⟨hx, hL⟩ := (hmem x).mp hx
        have hy := hcl x _ hx hU
        have hle : ℓ q ≤ ℓ x.1 := hU.level hP.strat
        have hne : ℓ q ≠ L := fun e => hn ((hmem _).mpr ⟨hy, e⟩)
        exact (hlow q vs).trans (and_iff_right ⟨hy, by omega⟩)
      have hsep : ∀ q vs, (q, vs) ∈ low → ¬ P.D.instOf q vs ∈ xs.filter (fun x => ℓ x.1 = L) := by
        intro q vs hq hc
        have h₁ := ((hlow q vs).mp hq).1.2
        have h₂ : ℓ q = L := ((hmem _).mp hc).2
        omega
      have hres := climb_iff hcons hP he hC hE (fun _ _ => Iff.rfl) hsep fuel 0 [] cur
        (fun q vs => ⟨fun h => (by cases h), fun h => h.elim⟩) hcur
      have := levelsF_iff hcons hP he hr hxs hcl (fuel := fuel) k (L + 1) (low ++ cur) res (fun q vs => by
        rw [List.mem_append, hlow q vs, hres q vs, hmem]
        constructor
        · rintro (⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩)
          · exact ⟨⟨h₁, by omega⟩, h₃⟩
          · have h₂ : ℓ q = L := h₂
            exact ⟨⟨h₁, by omega⟩, h₃⟩
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          by_cases hq : ℓ q = L
          · exact .inr ⟨⟨h₁, hq⟩, h₃⟩
          · exact .inl ⟨⟨h₁, by omega⟩, h₃⟩) h
      intro q vs
      rw [this q vs]
      have : L + 1 + k = L + (k + 1) := by omega
      rw [this]
    · cases h

/-- **What `extF` computes is `ext(p)(V̄)`** (§3.6). -/
theorem extF_iff {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p) {V : List Term} (hV : RInst.Typed P.D (p, V)) {fuel : Nat}
    {rows : List (List Term)} (h : extF P cons cls ℓ fuel p V = some rows) (ā : List Term) :
    ā ∈ rows ↔ P.ExtOf cls ℓ p ā ∧ P.D.relArgs p ā = V := by
  have hr : RInst.Good P cls p (p, V) := ⟨.refl, hV⟩
  unfold extF at h
  split at h
  · rename_i xs hxs
    obtain ⟨A, hA, rfl⟩ := of_map h
    obtain ⟨h₁, h₂, h₃⟩ := closeF_sound (r := (p, V)) fuel _ xs (fun x hx => by
      rw [List.mem_singleton.mp hx]; exact .refl) hxs
    have hall := levelsF_iff hcons hP he hr h₁ h₃ (ℓ p + 1) 0 [] A (fun q vs =>
      ⟨fun h => (by cases h), fun h => absurd h.1.2 (Nat.not_lt_zero _)⟩) hA
    rw [List.mem_filter, decide_eq_true_eq, mem_rowsOf, hall p ā]
    constructor
    · rintro ⟨⟨_, hm⟩, hā⟩
      refine ⟨?_, hā⟩
      obtain ⟨sig, hsig, hW⟩ := hV
      have hsig' : P.D.predSig p = some sig := hsig
      obtain ⟨c, σ, hc, _, hv, _⟩ := modelAt_inv (P := P.withModel _) hP.clauses.withModel hsig'
        ((PerfectModel.fixpoint hP.strat _ _).1 hm)
      have hl : ā.length = sig.length := by
        rw [← hv, List.length_map]; exact (hP.clauses.pred _ sig hsig' c hc).arity
      refine ⟨he, sig, hsig', hl, inpVW_of_pick hl ?_, hm⟩
      rw [← Decls.relArgs_eq hsig', hā]
      exact hW
    · rintro ⟨⟨_, _, _, _, _, hm⟩, hā⟩
      refine ⟨⟨⟨?_, by omega⟩, hm⟩, hā⟩
      have : P.D.instOf p ā = (p, V) := by rw [← hā]; rfl
      rw [this]
      exact h₂ _ List.mem_cons_self
  · cases h

end Climb

/-! ### The answers of a bulk query -/

/-- Two most general unifiers with a tuple of values are the same substitution. -/
theorem IsMgu.app_eq {θ θ' : Subst} {ts us : List Term} (h : IsMgu θ ts us) (h' : IsMgu θ' ts us)
    (hg : ∀ u, u ∈ us → u.vars = []) (x : Var) : θ.app x = θ'.app x := by
  obtain ⟨π, hπ, hout⟩ := h.variant h'
  have hus : Term.varsL us = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨u, hu, hzu⟩ := Term.mem_varsL.mp hz
    rw [hg u hu] at hzu; cases hzu
  by_cases hx : x ∈ Term.varsL ts
  · have hgr : (θ.app x).vars = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      have h₁ : z ∈ Term.varsL (Term.substL θ ts) := (Term.mem_varsL_substL ts).mpr ⟨x, hx, hz⟩
      rw [h.unif] at h₁
      obtain ⟨y, hy, _⟩ := (Term.mem_varsL_substL us).mp h₁
      rw [hus] at hy; cases hy
    rw [hπ x]
    exact (Term.ren_ground π _ hgr).symm
  · have hx' : x ∉ Term.varsL ts ++ Term.varsL us := by rw [hus, List.append_nil]; exact hx
    rw [Subst.app_of_none (h.not_dom hx'), Subst.app_of_none (h'.not_dom hx')]

/-- The instances of `t` at the rows of `ext(p)` that unify with `ū`, by rounds. -/
def byRoundsF (P : Program) (cons : List Sym) (cls : Sym → List (List Var × Goal)) (lev : Sym → Nat) (fuel : Nat) (t : Term) (p : Ref) (ū : List Term) :
    Option (List Term) :=
  (extF P cons cls lev fuel p.sym (P.D.relArgs p.sym ū)).map (fun rows =>
    rows.filterMap (fun ā => (unify ū ā).map (fun η => t.subst η)))

/-- **What `byRoundsF` gives are the bulk answers** (§3.6). -/
theorem byRoundsF_iff {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} (hP : P.Standing13 cls ℓ) {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons) {p : Ref}
    (he : P.D.gpuEligible p.sym) {ū : List Term} (hV : RInst.Typed P.D (p.sym, P.D.relArgs p.sym ū)) {fuel : Nat} {t : Term}
    {A : List Term} (h : byRoundsF P cons cls ℓ fuel t p ū = some A) (v : Term) :
    v ∈ A ↔ BulkAns (P.spec cls ℓ) t p.sym ū v := by
  unfold byRoundsF at h
  obtain ⟨rows, hrows, rfl⟩ := of_map h
  have hrow := extF_iff hcons hP he hV hrows
  obtain ⟨sig, hsig, hW⟩ := hV
  have hsig' : P.D.predSig p.sym = some sig := hsig
  -- a row that unifies with `ū` has its relation arguments, which are values
  have hrel : ∀ {ā : List Term} {η : Subst}, P.ExtOf cls ℓ p.sym ā → IsMgu η ū ā → P.D.relArgs p.sym ā = P.D.relArgs p.sym ū := by
    intro ā η hā hη
    have hg : ∀ u, u ∈ ā → u.vars = [] := (hP.okD.bulkTyped ⟨p.sym, Inst.id⟩ _ ā
      ⟨sig, hsig', instSubst_id, rfl⟩ hā).closed
    have h₁ := congrArg (P.D.relArgs p.sym) hη.unif
    rw [Decls.relArgs_substL, Decls.relArgs_substL] at h₁
    have h₂ : Term.substL η (P.D.relArgs p.sym ā) = P.D.relArgs p.sym ā := by
      refine Term.substL_of_ground (fun z hz => ?_)
      obtain ⟨u, hu, hzu⟩ := Term.mem_varsL.mp hz
      rw [Decls.relArgs_eq hsig'] at hu
      rw [hg u (mem_of_mem_pick hu)] at hzu; cases hzu
    have h₃ : Term.substL η (P.D.relArgs p.sym ū) = P.D.relArgs p.sym ū := by
      refine Term.substL_of_ground (fun z hz => ?_)
      obtain ⟨u, hu, hzu⟩ := Term.mem_varsL.mp hz
      rw [hW.closed u hu] at hzu; cases hzu
    rw [h₂, h₃] at h₁
    exact h₁.symm
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨ā, hā, hv⟩
    obtain ⟨η, hη, rfl⟩ := of_map hv
    exact ⟨ā, η, ((hrow ā).mp hā).1, unify_some hη, rfl⟩
  · rintro ⟨ā, η, hā, hη, rfl⟩
    have hā' : P.ExtOf cls ℓ p.sym ā := hā
    refine ⟨ā, (hrow ā).mpr ⟨hā', hrel hā' hη⟩, ?_⟩
    have hg : ∀ u, u ∈ ā → u.vars = [] := (hP.okD.bulkTyped ⟨p.sym, Inst.id⟩ _ ā
      ⟨sig, hsig', instSubst_id, rfl⟩ hā').closed
    cases hu : unify ū ā with
    | none => exact absurd ⟨η, hη.unif⟩ (unify_none hu)
    | some θ =>
      rw [Option.map_some]
      congr 1
      exact Term.subst_congr t (fun x _ => (unify_some hu).app_eq hη hg x)

end StreamLog
