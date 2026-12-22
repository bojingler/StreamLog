/-
StreamLog v0.13.3: the hypotheses of Lemma 11 derived from the configuration typing.

`State13.NamesOk` holds in every well-typed state of v0.13 (`WTW13U.namesOk`): the names of
`Ext` are channels, so no future, channel or end of the state has one; and the names of a
search status are names of the task's process or of `Ext`, by an invariant of the reference
traversal (`trav_names`): a branch holds only names of the query's arguments and of `Ext`,
because a clause body is typed in the empty world, a completion of a built-in and the value
of an aggregate are values of name-free types, and an mgu brings no name its problem lacks.

`Program.NamesOk` follows from `Program.Ok` for the procedure bodies (their free names are
in the world `Δ₀`, `Typed.fn_dom`); for the rows of `ext(p)` it is a hypothesis on that
parameter (`Program.BulkNames`), as `bulkTyped` is.
-/
import StreamLog.Preservation13

namespace StreamLog

/-! ### Names of goals -/

/-- The names in a goal. -/
def Goal.names : Goal → List Name
  | .nil => []
  | .unify t₁ t₂ G => t₁.names ++ t₂.names ++ G.names
  | .call _ ū G => Term.namesL ū ++ G.names
  | .ex _ _ G => G.names
  | .neg _ ū G => Term.namesL ū ++ G.names
  | .agg _ d _ _ ū G => d.names ++ Term.namesL ū ++ G.names

theorem Subst.Rng.of_eraseL {n : Name} :
    ∀ {θ : Subst} {xs : List Var}, (θ.eraseL xs).Rng n → θ.Rng n
  | _, [], h => h
  | θ, x :: xs, h => Subst.Rng.of_erase (Subst.Rng.of_eraseL (θ := θ.erase x) (xs := xs) h)

theorem Goal.names_subst {n : Name} :
    ∀ {θ : Subst} (G : Goal), n ∈ (G.subst θ).names → n ∈ G.names ∨ θ.Rng n
  | _, .nil, h => by simp [Goal.subst, Goal.names] at h
  | θ, .unify t₁ t₂ G, h => by
    simp only [Goal.subst, Goal.names, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · rcases Term.names_subst t₁ h with h' | h'
      · exact Or.inl (Or.inl (Or.inl h'))
      · exact Or.inr h'
    · rcases Term.names_subst t₂ h with h' | h'
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact Or.inr h'
    · rcases Goal.names_subst G h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | θ, .call p ū G, h => by
    simp only [Goal.subst, Goal.names, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases Term.namesL_subst ū h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases Goal.names_subst G h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | θ, .ex x τ G, h => by
    simp only [Goal.subst, Goal.names] at h ⊢
    rcases Goal.names_subst G h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Subst.Rng.of_erase h')
  | θ, .neg p ū G, h => by
    simp only [Goal.subst, Goal.names, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases Term.namesL_subst ū h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases Goal.names_subst G h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | θ, .agg k d zs p ū G, h => by
    simp only [Goal.subst, Goal.names, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · rcases Term.names_subst d h with h' | h'
      · exact Or.inl (Or.inl (Or.inl h'))
      · exact Or.inr h'
    · rcases Term.namesL_subst ū h with h' | h'
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact Or.inr (Subst.Rng.of_eraseL h')
    · rcases Goal.names_subst G h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

theorem Goal.names_thread {n : Name} :
    ∀ (B G : Goal), n ∈ (B ▹ₚ G).names → n ∈ B.names ∨ n ∈ G.names
  | .nil, _, h => Or.inr h
  | .unify t₁ t₂ B, G, h => by
    simp only [Goal.thread, Goal.names, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases Goal.names_thread B G h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | .call p ū B, G, h => by
    simp only [Goal.thread, Goal.names, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases Goal.names_thread B G h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | .ex x τ B, G, h => by
    simp only [Goal.thread, Goal.names] at h ⊢
    exact Goal.names_thread B G h
  | .neg p ū B, G, h => by
    simp only [Goal.thread, Goal.names, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases Goal.names_thread B G h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | .agg k d zs p ū B, G, h => by
    simp only [Goal.thread, Goal.names, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases Goal.names_thread B G h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

theorem Goal.names_eqs {n : Name} :
    ∀ (ts ws : List Term) (G : Goal), n ∈ (Goal.eqs ts ws G).names →
      n ∈ Term.namesL ts ∨ n ∈ Term.namesL ws ∨ n ∈ G.names
  | t :: ts, w :: ws, G, h => by
    simp only [Goal.eqs, Goal.names, Term.namesL, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · rcases Goal.names_eqs ts ws G h with h' | h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inl (Or.inr h'))
      · exact Or.inr (Or.inr h')
  | [], _, G, h => by simp only [Goal.eqs] at h; exact Or.inr (Or.inr h)
  | _ :: _, [], G, h => by simp only [Goal.eqs] at h; exact Or.inr (Or.inr h)

theorem Subst.zip_rng {n : Name} :
    ∀ (ys : List Var) (ū : List Term), (Subst.zip ys ū).Rng n → n ∈ Term.namesL ū
  | [], _, ⟨_, _, h, _⟩ => by cases h
  | _ :: _, [], ⟨_, _, h, _⟩ => by cases h
  | y :: ys, u :: ū, ⟨z, t, hz, ht⟩ => by
    simp only [Subst.zip, Subst.upd] at hz
    simp only [Term.namesL, List.mem_append]
    split at hz
    · cases hz; exact Or.inl ht
    · exact Or.inr (Subst.zip_rng ys ū ⟨z, t, hz, ht⟩)

theorem Term.namesL_pick {n : Name} :
    ∀ (m : IO) (ms : List IO) (ū : List Term), n ∈ Term.namesL (pick m ms ū) → n ∈ Term.namesL ū
  | m, m' :: ms, u :: ū, h => by
    simp only [pick] at h
    simp only [Term.namesL, List.mem_append]
    split at h
    · simp only [Term.namesL, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Term.namesL_pick m ms ū h)
    · exact Or.inr (Term.namesL_pick m ms ū h)
  | _, [], _, h => by simp [pick, Term.namesL] at h
  | _, _ :: _, [], h => by simp [pick, Term.namesL] at h

/-! ### Values of name-free types and terms of the empty world -/

section NameFree

variable {D : Decls} {Δ : NCtx}

theorem exists_mem_zip_left' {α β : Type} {a : α} :
    ∀ {as : List α} {bs : List β}, a ∈ as → as.length = bs.length → ∃ b, (a, b) ∈ as.zip bs
  | x :: as, y :: bs, h, hl => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨y, List.mem_cons_self⟩
    · obtain ⟨b, hb⟩ := exists_mem_zip_left' h (Nat.succ.inj hl)
      exact ⟨b, List.mem_cons_of_mem _ hb⟩
  | [], _, h, _ => by cases h
  | _ :: _, [], _, hl => by simp at hl

theorem Term.namesL_nil_of {ts : List Term} (h : ∀ t, t ∈ ts → t.names = []) :
    Term.namesL ts = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Term.namesL, List.append_eq_nil_iff]
    exact ⟨h t List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

/-- A term of a name-free type has no name. -/
theorem HasTy.names_nameFree {Γ : Ctx} {t : Term} {τ : Ty} (h : HasTy D Δ Γ t τ)
    (hτ : τ.NameFree D) : t.names = [] := by
  induction h with
  | var _ => rfl
  | const _ => rfl
  | @con Γ g args τs δ targs hc hl _ ih =>
    show Term.namesL args = []
    obtain ⟨τs₀, πs, hcs, hp, hlen, _, rfl⟩ := hc
    refine Term.namesL_nil_of (fun a ha => ?_)
    obtain ⟨σ, hz⟩ := exists_mem_zip_left' ha hl
    refine ih (a, σ) hz (fun hn => hτ ?_)
    obtain ⟨⟨τ₀, σ'⟩, hm, e⟩ := List.mem_map.mp
      (show (a, σ) ∈ (args.zip τs₀).map (Prod.map id (Ty.isubst (instOf πs targs))) by
        rw [← List.zip_map_right]; exact hz)
    simp only [Prod.map, Prod.mk.injEq, id] at e
    obtain ⟨rfl, rfl⟩ := e
    exact .data hcs hp hlen (List.of_mem_zip hm).2 hn
  | chan _ => exact absurd .ch hτ
  | fut _ => exact absurd .fut hτ
  | sndEnd _ => exact absurd .snd hτ
  | rcvEnd _ => exact absurd .rcv hτ
  | @set Γ vs τ _ _ ih =>
    show Term.namesL vs = []
    exact Term.namesL_nil_of (fun v hv => ih v hv (Ty.NameFree.of_set hτ))

theorem TyL.names_nameFree {Γ : Ctx} {ts : List Term} {τs : List Ty} (h : TyL D Δ Γ ts τs)
    (hτ : ∀ τ, τ ∈ τs → τ.NameFree D) : Term.namesL ts = [] := by
  induction h with
  | nil => rfl
  | cons hu _ ih =>
    simp only [Term.namesL, List.append_eq_nil_iff]
    exact ⟨hu.names_nameFree (hτ _ List.mem_cons_self),
      ih (fun τ hτ' => hτ τ (List.mem_cons_of_mem _ hτ'))⟩

theorem QArgs.namesL_nil {Γ : Ctx} {sig : List (IO × Ty)} {ū : List Term}
    (h : QArgs D NCtx.empty Γ sig ū) : Term.namesL ū = [] := by
  induction h with
  | nil => rfl
  | cons hu _ _ ih =>
    simp only [Term.namesL, List.append_eq_nil_iff]
    exact ⟨hu.names_nil, ih⟩

/-- A goal typed in the empty world has no name. -/
theorem PTyped.goal_names_nil {O : VSet} {Γ : Ctx} {G : Goal} (h : PTyped D NCtx.empty O Γ G) :
    G.names = [] := by
  induction h with
  | nil _ => rfl
  | unify h₁ h₂ _ ih =>
    simp only [Goal.names, List.append_eq_nil_iff]
    exact ⟨⟨h₁.names_nil, h₂.names_nil⟩, ih⟩
  | call hq _ ih =>
    obtain ⟨_, _, ha, _⟩ := hq
    simp only [Goal.names, List.append_eq_nil_iff]
    exact ⟨ha.namesL_nil, ih⟩
  | ex _ _ ih => exact ih
  | neg hq _ _ ih =>
    obtain ⟨_, _, ha, _⟩ := hq
    simp only [Goal.names, List.append_eq_nil_iff]
    exact ⟨ha.namesL_nil, ih⟩
  | agg _ _ hq _ _ _ hd _ ih =>
    obtain ⟨_, _, ha, _⟩ := hq
    simp only [Goal.names, List.append_eq_nil_iff]
    exact ⟨⟨hd.names_nil, ha.namesL_nil⟩, ih⟩

theorem AggRes.nameFree {k : AggKind} {τs : List Ty} {τ : Ty} (h : AggRes D k τs τ) :
    τ.NameFree D := by
  cases h with
  | count => exact Ty.NameFree.base D .int
  | sumInt => exact Ty.NameFree.base D .int
  | sumRat => exact Ty.NameFree.base D .rat
  | min h => exact h
  | max h => exact h

end NameFree

end StreamLog

namespace StreamLog

/-! ### The names of a search -/

section Trav

variable {P : Program} {Δ : NCtx}

theorem mem_pick {α : Type} {x : α} :
    ∀ (m : IO) (ms : List IO) (as : List α), x ∈ pick m ms as → x ∈ as
  | m, m' :: ms, a :: as, h => by
    simp only [pick] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_pick m ms as h)
    · exact List.mem_cons_of_mem _ (mem_pick m ms as h)
  | _, [], _, h => by simp [pick] at h
  | _, _ :: _, [], h => by simp [pick] at h

/-- The names the search for `p(ū)` may hold: those of `ū` and of `Ext`. -/
def QNames (P : Program) (ū : List Term) (n : Name) : Prop :=
  n ∈ Term.namesL ū ∨ P.D.ext n ≠ none

/-- A branch holds only such names, in its tuple and in its goal. -/
def BranchNames (P : Program) (ū : List Term) (b : Branch) : Prop :=
  (∀ n, n ∈ Term.namesL b.1 → QNames P ū n) ∧ (∀ n, n ∈ b.2.names → QNames P ū n)

/-- A completion of a built-in at the head of a well-moded branch has no name. -/
theorem WM.builtin_names (hP : P.Ok) {ts : List Term} {τs : List Ty} {b : Sym}
    {ū : List Term} {G : Goal} {sch : Schema} {wout : List Term}
    (h : WM P.D Δ ts τs (.call (.builtin b) ū G)) (hsch : P.D.builtinSig b = some sch)
    (hw : wout ∈ P.completions b (pick .inp sch.modes ū)) : Term.namesL wout = [] := by
  obtain ⟨O, Γ, hU, hG, _, _⟩ := h
  cases hG with
  | call hq _ =>
    obtain ⟨sig, hs, ha, _⟩ := hq
    obtain ⟨sch', hsch', s, hsnf, rfl⟩ := hs
    rw [hsch] at hsch'
    cases hsch'
    have hm : (sch.inst s).map Prod.fst = sch.modes := Schema.inst_modes sch s
    have hin := ha.pick_typed .inp
    rw [hm] at hin
    have hinc : ∀ x, x ∉ Term.varsL (pick .inp sch.modes ū) := by
      intro x hx
      exact hU.not_isG x (ha.pick_inp_ground x (by rw [hm]; exact hx))
    have hw' : TyL P.D Δ Ctx.empty wout (pick .out sch.modes ((sch.inst s).map Prod.snd)) :=
      (hP.builtins b sch hsch).typed (sch.inst s) ⟨s, hsnf, rfl⟩ Δ _ wout
        (hin.of_no_vars hinc Ctx.empty) hw
    refine hw'.names_nameFree (fun τ hτ => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_pick _ _ _ hτ)
    exact (hP.builtins b sch hsch).nameFree (sch.inst s) ⟨s, hsnf, rfl⟩ e he

/-- The value of an aggregate at the head of a well-moded branch has no name. -/
theorem WM.agg_names (hP : P.Ok) {ts : List Term} {τs : List Ty} {k : AggKind} {d : Term}
    {zs : List (Var × Ty)} {p : PredSym} {ū : List Term} {G : Goal} {S : List (List Term)}
    {v : Term} (h : WM P.D Δ ts τs (.agg k d zs p ū G))
    (hvars : ∀ x, x ∈ Term.varsL ū → x ∈ zs.map Prod.fst)
    (hcoll : P.collects p (canonAtom (zs.map Prod.fst) ū) zs.length = .exhausted S)
    (hagg : P.aggregate k S = some v) : v.names = [] := by
  obtain ⟨O, Γ, hU, hG, _, _⟩ := h
  cases hG with
  | agg hz hnd hq _ hz₁ hres _ _ =>
    obtain ⟨_, hv⟩ := hP.aggTyped hq hnd hz hz₁ hvars hres hcoll hagg
    exact hv.names_nameFree hres.nameFree

/-- **The names of the reference traversal**: every branch it reaches, and every answer
substitution, holds only names of the query's arguments and of `Ext`. -/
theorem trav_names (hP : P.Ok) {p : PredSym} {ū : List Term} (hr : Realized P.D Δ p ū)
    {c : IterCfg} (h : Trav P p ū c) :
    (∀ b, b ∈ c.1 → BranchNames P ū b) ∧ (∀ η, η ∈ c.2 → ∀ n, η.Rng n → QNames P ū n) := by
  induction h with
  | refl =>
    refine ⟨fun b hb => ?_, fun η hη => by cases hη⟩
    rw [List.mem_singleton.mp hb]
    refine ⟨fun n hn => Or.inl hn, fun n hn => ?_⟩
    simp only [rootBranch, Goal.names, List.mem_append] at hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · simp at hn
  | @tail c₁ c₂ hpre hst ih =>
    obtain ⟨ihb, ihy⟩ := ih
    obtain ⟨sig, _, hwm, _⟩ := lemma5_trav' hP hr hpre
    cases hst with
    | @step Ξ Ξ' Y hs =>
      refine ⟨fun b' hb' => ?_, ihy⟩
      have rest : ∀ b₀ Ξ₀, Ξ = b₀ :: Ξ₀ → ∀ b', b' ∈ Ξ₀ → BranchNames P ū b' :=
        fun b₀ Ξ₀ e b' hb' => ihb b' (by rw [e]; exact List.mem_cons_of_mem _ hb')
      cases hs with
      | @unify r t₁ t₂ G Ξ₀ η hη =>
        have top := ihb _ List.mem_cons_self
        rcases List.mem_cons.mp hb' with rfl | hb'
        · refine ⟨fun n hn => ?_, fun n hn => ?_⟩
          · rcases Term.namesL_subst r hn with h' | h'
            · exact top.1 n h'
            · rcases IsMgu.rng_names hη h' with h'' | h''
              · exact top.2 n (by
                  simp only [Goal.names, List.mem_append]
                  exact Or.inl (Or.inl (Term.namesL_single h'')))
              · exact top.2 n (by
                  simp only [Goal.names, List.mem_append]
                  exact Or.inl (Or.inr (Term.namesL_single h'')))
          · rcases Goal.names_subst G hn with h' | h'
            · exact top.2 n (by simp only [Goal.names, List.mem_append]; exact Or.inr h')
            · rcases IsMgu.rng_names hη h' with h'' | h''
              · exact top.2 n (by
                  simp only [Goal.names, List.mem_append]
                  exact Or.inl (Or.inl (Term.namesL_single h'')))
              · exact top.2 n (by
                  simp only [Goal.names, List.mem_append]
                  exact Or.inl (Or.inr (Term.namesL_single h'')))
        · exact rest _ _ rfl b' hb'
      | fail _ => exact rest _ _ rfl b' hb'
      | @ex r x τ G Ξ₀ x' _ _ _ =>
        have top := ihb _ List.mem_cons_self
        rcases List.mem_cons.mp hb' with rfl | hb'
        · refine ⟨top.1, fun n hn => ?_⟩
          rcases Goal.names_subst G hn with h' | h'
          · exact top.2 n h'
          · have := single_rng h'; simp [Term.names] at this
        · exact rest _ _ rfl b' hb'
      | @call r p' ū' G Ξ₀ cs hv _ =>
        have top := ihb _ List.mem_cons_self
        rcases List.mem_append.mp hb' with hb' | hb'
        · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hb'
          obtain ⟨_, _, hok⟩ := hP.pureOk p' cs hv
          have hnil := (hok cl hcl).typed.goal_names_nil
          refine ⟨top.1, fun n hn => ?_⟩
          rcases Goal.names_subst _ hn with h' | h'
          · rcases Goal.names_thread _ _ h' with h'' | h''
            · rw [hnil] at h''; cases h''
            · exact top.2 n (by simp only [Goal.names, List.mem_append]; exact Or.inr h'')
          · exact top.2 n (by
              simp only [Goal.names, List.mem_append]; exact Or.inl (Subst.zip_rng _ _ h'))
        · exact rest _ _ rfl b' hb'
      | @builtin r b ū' G Ξ₀ sch hsch _ =>
        have top := ihb _ List.mem_cons_self
        have hwm' := (hwm _ List.mem_cons_self).1
        rcases List.mem_append.mp hb' with hb' | hb'
        · obtain ⟨wout, hw, rfl⟩ := List.mem_map.mp hb'
          have hnil := WM.builtin_names hP hwm' hsch hw
          refine ⟨top.1, fun n hn => ?_⟩
          rcases Goal.names_eqs _ _ _ hn with h' | h' | h'
          · exact top.2 n (by
              simp only [Goal.names, List.mem_append]
              exact Or.inl (Term.namesL_pick _ _ _ h'))
          · rw [hnil] at h'; cases h'
          · exact top.2 n (by simp only [Goal.names, List.mem_append]; exact Or.inr h')
        · exact rest _ _ rfl b' hb'
      | notYes _ _ => exact rest _ _ rfl b' hb'
      | @notNo r q ū' G Ξ₀ _ _ =>
        have top := ihb _ List.mem_cons_self
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact ⟨top.1, fun n hn => top.2 n (by
            simp only [Goal.names, List.mem_append]; exact Or.inr hn)⟩
        · exact rest _ _ rfl b' hb'
      | notDiv _ _ => exact ihb b' hb'
      | @aggVal r k d zs q ū' G Ξ₀ S v hvars hcoll hagg _ =>
        have top := ihb _ List.mem_cons_self
        have hwm' := (hwm _ List.mem_cons_self).1
        have hnil := WM.agg_names hP hwm' hvars hcoll hagg
        rcases List.mem_cons.mp hb' with rfl | hb'
        · refine ⟨top.1, fun n hn => ?_⟩
          simp only [Goal.names, List.mem_append] at hn
          rcases hn with (hn | hn) | hn
          · exact top.2 n (by
              simp only [Goal.names, List.mem_append]; exact Or.inl (Or.inl hn))
          · rw [hnil] at hn; cases hn
          · exact top.2 n (by simp only [Goal.names, List.mem_append]; exact Or.inr hn)
        · exact rest _ _ rfl b' hb'
      | aggNone _ _ _ => exact rest _ _ rfl b' hb'
      | aggDiv _ _ => exact ihb b' hb'
    | @yield r Ξ Y η hη =>
      have top := ihb _ List.mem_cons_self
      refine ⟨fun b' hb' => ihb b' (List.mem_cons_of_mem _ hb'), fun η' hη' n hn => ?_⟩
      rcases List.mem_append.mp hη' with hη' | hη'
      · exact ihy η' hη' n hn
      · rw [List.mem_singleton.mp hη'] at hn
        rcases IsMgu.rng_names hη hn with h' | h'
        · exact Or.inl h'
        · exact top.1 n h'

end Trav

end StreamLog

namespace StreamLog

/-! ### `State13.NamesOk` from `Δ ⊢ S` -/

section State

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- The arguments of a query form, and the template of an `all`, are free in it. -/
theorem QForm.names {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term}
    (h : QForm H p ū ot) :
    (∀ n, n ∈ Term.namesL ū → n ∈ H.fn) ∧ (∀ t, ot = some t → ∀ n, n ∈ t.names → n ∈ H.fn) := by
  cases h with
  | once =>
    refine ⟨fun n hn => ?_, fun t e => by cases e⟩
    simp only [Proc.fn, Action.names, List.mem_append]; exact Or.inl hn
  | ite =>
    refine ⟨fun n hn => ?_, fun t e => by cases e⟩
    simp only [Proc.fn, List.mem_append]; exact Or.inl (Or.inl hn)
  | all =>
    refine ⟨fun n hn => ?_, fun t e n hn => ?_⟩
    · simp only [Proc.fn, Action.names, List.mem_append]; exact Or.inl (Or.inr hn)
    · cases e
      simp only [Proc.fn, Action.names, List.mem_append]; exact Or.inl (Or.inl (Or.inr hn))

/-- The query of a typed query form is realized. -/
theorem QForm.realized {D : Decls} {Γ : Ctx} {Pi : PCtx} {H : Proc} {p : PredSym}
    {ū : List Term} {ot : Option Term} (hq : QForm H p ū ot) (hU : Γ.AllU)
    (h : Typed D VSet.empty Γ Δ Pi H) : Realized D Δ p ū := by
  cases hq with
  | once => cases h with | once hq _ => exact ⟨Γ, _, hU, hq⟩
  | ite => cases h with | ite hq _ _ => exact ⟨Γ, _, hU, hq⟩
  | all => cases h with | all hq _ _ _ _ _ _ => exact ⟨Γ, _, hU, hq⟩

/-- **`State13.NamesOk` holds in every well-typed state of v0.13**: the names of `Ext` are
channels, so no future, mailbox or end has one; the names of a search status are names of
the task's process or of `Ext` (`trav_names`). -/
theorem WTW13U.namesOk (hP : P.Ok) (h : WTW13U P Δ S Pis) : S.NamesOk P := by
  refine ⟨fun n hn => ?_, fun i H Ξ A hi => ?_⟩
  · obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨τ, rfl⟩ := hP.extCh n σ hσ
    have hΔ := h.agree n _ hσ
    refine ⟨?_, ?_, fun ⟨c, mb, hc, cp, cm, he, hn'⟩ => ?_⟩
    · cases hΦ : S.Φ n with
      | none => rfl
      | some f =>
        obtain ⟨τ', h₁, _⟩ := h.store n f hΦ
        rw [hΔ] at h₁; cases h₁
    · cases hM : S.M n with
      | none => rfl
      | some mb => exact absurd (h.disj n (by rw [hM]; exact Option.some_ne_none _)) hn
    · obtain ⟨τc, σsc, _, _, hends, _⟩ := h.mbox c mb hc
      obtain ⟨h₁, h₂⟩ := hends cp cm he
      rcases hn' with rfl | rfl
      · rw [hΔ] at h₁; cases h₁
      · rw [hΔ] at h₂; cases h₂
  · have ht := h.tasks i _ hi
    obtain ⟨Γ, hU, hty⟩ := ht.proc
    obtain ⟨p, ū, ot, Y, hq, htrav, hA⟩ := ht.inv Ξ A rfl
    have hr := hq.realized hU hty
    obtain ⟨hb, hy⟩ := trav_names hP hr htrav
    obtain ⟨hū, ht'⟩ := hq.names
    have lift : ∀ n, QNames P ū n → n ∈ H.fn ∨ P.D.ext n ≠ none := by
      rintro n (h' | h')
      · exact Or.inl (hū n h')
      · exact Or.inr h'
    refine ⟨fun b hb' n hn => lift n ((hb b hb').1 n hn), fun a ha n hn => ?_⟩
    cases ot with
    | none =>
      have hA' : Y = [] ∧ A = [] := hA
      rw [hA'.2] at ha; cases ha
    | some t =>
      have hA' : ∀ v, v ∈ A ↔ ∃ η, η ∈ Y ∧ v = t.subst η := hA
      obtain ⟨η, hη, rfl⟩ := (hA' a).mp ha
      rcases Term.names_subst t hn with h' | h'
      · exact Or.inl (ht' t rfl n h')
      · exact lift n (hy η hη n h')

end State

end StreamLog

namespace StreamLog

/-! ### `Program.NamesOk` from `Program.Ok` -/

section ProcNames

variable {D : Decls}

/-- The names of a typed term are in its world. -/
theorem HasTy.names_dom {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty} (h : HasTy D Δ Γ t τ) :
    ∀ n, n ∈ t.names → Δ n ≠ none := by
  induction h with
  | var _ => intro n hn; simp [Term.names] at hn
  | const _ => intro n hn; simp [Term.names] at hn
  | @con Γ g args τs δ targs _ hl _ ih =>
    intro n hn
    have hn' : n ∈ Term.namesL args := hn
    obtain ⟨a, ha, hna⟩ := Term.mem_namesL.mp hn'
    obtain ⟨σ, hz⟩ := exists_mem_zip_left' ha hl
    exact ih (a, σ) hz n hna
  | chan h => intro n hn; simp [Term.names] at hn; subst hn; rw [h]; exact Option.some_ne_none _
  | fut h => intro n hn; simp [Term.names] at hn; subst hn; rw [h]; exact Option.some_ne_none _
  | sndEnd h => intro n hn; simp [Term.names] at hn; subst hn; rw [h]; exact Option.some_ne_none _
  | rcvEnd h => intro n hn; simp [Term.names] at hn; subst hn; rw [h]; exact Option.some_ne_none _
  | @set Γ vs τ _ _ ih =>
    intro n hn
    have hn' : n ∈ Term.namesL vs := hn
    obtain ⟨v, hv, hnv⟩ := Term.mem_namesL.mp hn'
    exact ih v hv n hnv

theorem QArgs.names_dom {Δ : NCtx} {Γ : Ctx} {sig : List (IO × Ty)} {ū : List Term}
    (h : QArgs D Δ Γ sig ū) : ∀ n, n ∈ Term.namesL ū → Δ n ≠ none := by
  induction h with
  | nil => intro n hn; simp [Term.namesL] at hn
  | cons hu _ _ ih =>
    intro n hn
    simp only [Term.namesL, List.mem_append] at hn
    rcases hn with hn | hn
    · exact hu.names_dom n hn
    · exact ih n hn

theorem Query.names_dom {Δ : NCtx} {Γ Γ₁ : Ctx} {p : PredSym} {ū : List Term}
    (h : Query D Δ Γ p ū Γ₁) : ∀ n, n ∈ Term.namesL ū → Δ n ≠ none := by
  obtain ⟨_, _, ha, _⟩ := h
  exact ha.names_dom

theorem Cap.eq_of_mem_names {w : Cap} {n : Name} (h : n ∈ w.names) : w = .fut n := by
  cases w with
  | fut φ => simp [Cap.names] at h; rw [h]
  | pvar _ => simp [Cap.names] at h

theorem PArgs.names_dom {Δ : NCtx} {Γ : Ctx} {sig : List ParamTy} {es : List Actual}
    (h : PArgs D Δ Γ sig es) :
    ∀ n, n ∈ Actual.namesL es → Δ n ≠ none ∨ ∃ τ, (Cap.fut n, τ) ∈ pCaps sig es := by
  induction h with
  | nil => intro n hn; simp [Actual.namesL] at hn
  | val ht _ _ ih =>
    intro n hn
    simp only [Actual.namesL, Actual.names, List.mem_append] at hn
    rcases hn with hn | hn
    · exact Or.inl (ht.names_dom n hn)
    · rcases ih n hn with h' | ⟨τ, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨τ, by simp only [pCaps]; exact h'⟩
  | @prom τ sig w es _ ih =>
    intro n hn
    simp only [Actual.namesL, Actual.names, List.mem_append] at hn
    rcases hn with hn | hn
    · rw [Cap.eq_of_mem_names hn]
      exact Or.inr ⟨τ, by simp only [pCaps]; exact List.mem_cons_self⟩
    · rcases ih n hn with h' | ⟨τ', h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨τ', by simp only [pCaps]; exact List.mem_cons_of_mem _ h'⟩

theorem Cap.mem_namesL {ws : List Cap} {n : Name} (h : n ∈ Cap.namesL ws) :
    ∃ w, w ∈ ws ∧ n ∈ w.names := by
  induction ws with
  | nil => simp [Cap.namesL] at h
  | cons w ws ih =>
    simp only [Cap.namesL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨w, List.mem_cons_self, h⟩
    · obtain ⟨w', hw', h'⟩ := ih h
      exact ⟨w', List.mem_cons_of_mem _ hw', h'⟩

/-- **The free names of a typed process are in its world**, when the futures of its promise
context are. -/
theorem Typed.fn_dom {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}
    (h : Typed D O Γ Δ Pi P) :
    (∀ φ, Pi (.fut φ) ≠ none → Δ φ ≠ none) → ∀ n, n ∈ P.fn → Δ n ≠ none := by
  induction h with
  | nil _ _ => intro _ n hn; simp [Proc.fn] at hn
  | send hk _ ht _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact hk.names_dom n hn
    · exact ht.names_dom n hn
    · exact ih hPi n hn
  | recv hk _ _ _ _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with hn | hn
    · exact hk.names_dom n hn
    · exact ih hPi n hn
  | unify h₁ h₂ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact h₁.names_dom n hn
    · exact h₂.names_dom n hn
    · exact ih hPi n hn
  | @bind Γ Δ Pi w t τ P hw ht _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · rw [Cap.eq_of_mem_names hn] at hw
      exact hPi n (by rw [hw]; exact Option.some_ne_none _)
    · exact ht.names_dom n hn
    · exact ih (fun φ h' => hPi φ (PCtx.erase_ne_none h')) n hn
  | wait hk _ _ _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with hn | hn
    · exact hk.names_dom n hn
    · exact ih hPi n hn
  | call _ ha _ hcaps _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with hn | hn
    · rcases ha.names_dom n hn with h' | ⟨τ, h'⟩
      · exact h'
      · exact hPi n (by rw [hcaps _ _ h']; exact Option.some_ne_none _)
    · exact ih (fun φ h' => hPi φ (PCtx.eraseL_ne_none h')) n hn
  | spawn _ _ ha _ hcaps _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with hn | hn
    · rcases ha.names_dom n hn with h' | ⟨τ, h'⟩
      · exact h'
      · exact hPi n (by rw [hcaps _ _ h']; exact Option.some_ne_none _)
    · exact ih (fun φ h' => hPi φ (PCtx.eraseL_ne_none h')) n hn
  | once hq _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with hn | hn
    · exact hq.names_dom n hn
    · exact ih hPi n hn
  | ite hq _ _ ih₁ ih₂ =>
    intro hPi n hn
    simp only [Proc.fn, List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact hq.names_dom n hn
    · exact ih₁ hPi n hn
    · exact ih₂ hPi n hn
  | all hq ht _ hd _ _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with ((hn | hn) | hn) | hn
    · exact hd.names_dom n hn
    · exact ht.names_dom n hn
    · exact hq.names_dom n hn
    · exact ih hPi n hn
  | par hs _ _ ih₁ ih₂ =>
    intro hPi n hn
    simp only [Proc.fn, List.mem_append] at hn
    rcases hn with hn | hn
    · refine ih₁ (fun φ h' => hPi φ ?_) n hn
      rcases hs (.fut φ) with ⟨e, _⟩ | ⟨_, e⟩
      · exact absurd e h'
      · rw [← e]; exact h'
    · refine ih₂ (fun φ h' => hPi φ ?_) n hn
      rcases hs (.fut φ) with ⟨_, e⟩ | ⟨e, _⟩
      · rw [← e]; exact h'
      · exact absurd e h'
  | @newc Γ Δ Pi c τ κ P _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, List.mem_filter, decide_eq_true_eq] at hn
    have h' := ih (fun φ hφ => by
      by_cases e : φ = c
      · rw [e, NCtx.ext_same]; exact Option.some_ne_none _
      · rw [NCtx.ext_other _ e]; exact hPi φ hφ) n hn.1
    rwa [NCtx.ext_other _ hn.2] at h'
  | @newf Γ Δ Pi φ τ P _ _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, List.mem_filter, decide_eq_true_eq] at hn
    have h' := ih (fun ψ hψ => by
      by_cases e : ψ = φ
      · rw [e, NCtx.ext_same]; exact Option.some_ne_none _
      · rw [NCtx.ext_other _ e]
        rw [PCtx.ins_other _ (fun e' => e (Cap.fut.inj e'))] at hψ
        exact hPi ψ hψ) n hn.1
    rwa [NCtx.ext_other _ hn.2] at h'
  | ex _ _ _ ih =>
    intro hPi n hn
    exact ih hPi n hn
  | sendc hk _ ht _ _ hlen hcaps _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with ((hn | hn) | hn) | hn
    · rcases hk with hk | hk
      · exact hk.names_dom n hn
      · exact hk.names_dom n hn
    · exact ht.names_dom n hn
    · obtain ⟨w, hw, hnw⟩ := Cap.mem_namesL hn
      obtain ⟨σ, hz⟩ := exists_mem_zip_left' hw hlen
      rw [Cap.eq_of_mem_names hnw] at hz
      exact hPi n (by rw [hcaps _ _ hz]; exact Option.some_ne_none _)
    · exact ih (fun φ h' => hPi φ (PCtx.eraseL_ne_none h')) n hn
  | recvc hk _ _ _ _ _ _ _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, List.mem_append] at hn
    rcases hn with hn | hn
    · rcases hk with hk | hk
      · exact hk.names_dom n hn
      · exact hk.names_dom n hn
    · refine ih (fun φ h' => ?_) n hn
      cases hq : PCtx.insL _ _ (Cap.fut φ) with
      | none => exact absurd hq h'
      | some τ =>
        rcases PCtx.insL_some hq with h'' | h''
        · rw [List.zip_map_left] at h''
          obtain ⟨⟨y, σ⟩, _, e⟩ := List.mem_map.mp h''
          simp only [Prod.map, Prod.mk.injEq] at e
          cases e.1
        · exact hPi φ (by rw [h'']; exact Option.some_ne_none _)
  | on hk _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro hPi n hn
    simp only [Proc.fn, List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · rcases hk with hk | hk
      · exact hk.names_dom n hn
      · exact hk.names_dom n hn
    · refine ih₁ (fun φ h' => ?_) n hn
      cases hq : PCtx.insL _ _ (Cap.fut φ) with
      | none => exact absurd hq h'
      | some τ =>
        rcases PCtx.insL_some hq with h'' | h''
        · rw [List.zip_map_left] at h''
          obtain ⟨⟨y, σ⟩, _, e⟩ := List.mem_map.mp h''
          simp only [Prod.map, Prod.mk.injEq] at e
          cases e.1
        · exact hPi φ (by rw [h'']; exact Option.some_ne_none _)
    · exact ih₂ hPi n hn
  | @group Γ Δ Pi w q sig es P _ _ ha _ hcaps _ hw _ ih =>
    intro hPi n hn
    simp only [Proc.fn, Action.names, List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · rw [Cap.eq_of_mem_names hn] at hw
      exact hPi n (by rw [hw]; exact Option.some_ne_none _)
    · rcases ha.names_dom n hn with h' | ⟨τ, h'⟩
      · exact h'
      · exact hPi n (by rw [hcaps _ _ h']; exact Option.some_ne_none _)
    · exact ih (fun φ h' => hPi φ (PCtx.eraseL_ne_none h')) n hn
  | @newce Γ Δ Pi c cp cm μ κ P _ _ _ _ _ _ _ ih =>
    intro hPi n hn
    simp only [Proc.fn, List.mem_filter, decide_eq_true_eq] at hn
    have hle := NCtx.le_ext3 (Δ := Δ) (c := c) (cp := cp) (cm := cm)
    have h' := ih (fun φ hφ => by
      cases hd : Δ φ with
      | none => exact absurd hd (hPi φ hφ)
      | some σ =>
        by_cases e₁ : φ = cm
        · rw [e₁, NCtx.ext_same]; exact Option.some_ne_none _
        by_cases e₂ : φ = cp
        · rw [e₂, NCtx.ext_other _ (fun e => e₁ (e₂.trans e)), NCtx.ext_same]
          exact Option.some_ne_none _
        by_cases e₃ : φ = c
        · rw [e₃, NCtx.ext_other _ (fun e => e₁ (e₃.trans e)),
            NCtx.ext_other _ (fun e => e₂ (e₃.trans e)), NCtx.ext_same]
          exact Option.some_ne_none _
        rw [NCtx.ext_other _ e₁, NCtx.ext_other _ e₂, NCtx.ext_other _ e₃, hd]
        exact Option.some_ne_none _) n hn.1
    obtain ⟨_, h₁, h₂, h₃⟩ := hn
    rwa [NCtx.ext_other _ h₃, NCtx.ext_other _ h₂, NCtx.ext_other _ h₁] at h'

theorem paramProm_fut : ∀ (sig : List ParamTy) (ys : List Var) (φ : Name),
    paramProm sig ys (.fut φ) = none
  | .prom τ :: sig, y :: ys, φ => by
    show (paramProm sig ys).ins (.pvar y) τ (.fut φ) = none
    rw [PCtx.ins_other _ (fun e => by cases e)]; exact paramProm_fut sig ys φ
  | .val _ _ :: sig, _ :: ys, φ => paramProm_fut sig ys φ
  | [], _, _ => rfl
  | _ :: _, [], _ => by cases ‹ParamTy› <;> rfl

/-- The rows of `ext(p)` hold no names but those of `Ext` (a hypothesis on that parameter,
as `bulkTyped` is). -/
def Program.BulkNames (P : Program) : Prop :=
  ∀ p ā, P.bulkExt p ā → ∀ n, n ∈ Term.namesL ā → P.D.ext n ≠ none

/-- **`Program.NamesOk` from `Program.Ok`**, with the rows of `ext(p)` as a hypothesis:
procedure bodies are typed under `Δ₀`, so their free names are those of `Ext`. -/
theorem Program.namesOk {P : Program} (hP : P.Ok) (hB : P.BulkNames) : P.NamesOk where
  proc q ys B hv n hn := by
    obtain ⟨sig, _, hok⟩ := hP.procOk q ys B hv
    exact hok.typed.fn_dom (fun φ h => absurd (paramProm_fut sig ys φ) h) n hn
  bulk := hB

end ProcNames

end StreamLog

namespace StreamLog

/-! ### Lemma 11 for well-typed states -/

section Lemma11WT

variable {P : Program} {Δ : NCtx} {S S' : State13} {ℓ : Label13} {i : Ident}

theorem WT13.namesOk (hP : P.Ok) (h : WT13 P Δ S) : S.NamesOk P := by
  obtain ⟨Pis, h⟩ := h
  exact h.toWTW13U.namesOk hP

/-- **Lemma 11 in a well-typed state**: every name reachable after a step was reachable
before, was not allocated (the step allocated it), or is a name of `Ext`. Under
`Program.Ok` and `Program.BulkNames`. -/
theorem lemma11_wt (hP : P.Ok) (hB : P.BulkNames) (h : WT13 P Δ S) (hs : TStep13 P S ℓ i S') :
    ∀ n, Reach S' n → Reach S n ∨ Unalloc13 P S n ∨ P.D.ext n ≠ none :=
  lemma11 (Program.namesOk hP hB) (h.namesOk hP) hs

/-- A closed channel stays closed. -/
theorem lemma11_closed_wt (hP : P.Ok) (hB : P.BulkNames) (h : WT13 P Δ S)
    (hs : TStep13 P S ℓ i S') {c : Name} (hc : Closed S c) : Closed S' c :=
  lemma11_closed (Program.namesOk hP hB) (h.namesOk hP) hs hc

/-- An abandoned channel stays abandoned. -/
theorem lemma11_abandoned_wt (hP : P.Ok) (hB : P.BulkNames) (h : WT13 P Δ S)
    (hs : TStep13 P S ℓ i S') {c : Name} (hc : Abandoned S c) : Abandoned S' c :=
  lemma11_abandoned (Program.namesOk hP hB) (h.namesOk hP) hs hc

/-- A channel of `Ext` is neither closed nor abandoned in any well-typed state. -/
theorem ext_not_closed_wt (hP : P.Ok) (h : WT13 P Δ S) {c : Name} (hc : P.D.ext c ≠ none) :
    ¬ Closed S c ∧ ¬ Abandoned S c :=
  ext_not_closed (h.namesOk hP) hc

end Lemma11WT

end StreamLog
