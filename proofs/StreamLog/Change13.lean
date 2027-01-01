/-
StreamLog v0.13.14, §3.1: **another renaming of the names that are not there yet**.

`Iso S S'` says nothing of the names that no state has allocated. Before a step that makes a channel or a future, the renaming can be
changed there (`Iso.change`), so that it takes the new name of the one state to the new name of the other. And the renaming of a task can be
chosen to be `ν` on any allocated names, those of a message that the task is about to take, say (`Task.Same.choose`): the binders of a
process are not allocated.
-/
import StreamLog.RenProc
import StreamLog.NamesOk13

namespace StreamLog

/-! ### A renaming of names matters only on the names that occur -/

theorem Term.map_ren_names_congr {ρ ν ν' : Ren} {ts : List Term} (h : ∀ n, n ∈ Term.namesL ts → ν.f n = ν'.f n) :
    ts.map (Term.ren ρ ν) = ts.map (Term.ren ρ ν') := by
  rw [← Term.renL_eq_map, ← Term.renL_eq_map]; exact Term.renL_congr₂ ts (fun _ _ => rfl) h

theorem Goal.ren_names_congr {ρ ν ν' : Ren} : ∀ G : Goal, (∀ n, n ∈ G.names → ν.f n = ν'.f n) → G.ren ρ ν = G.ren ρ ν'
  | .nil, _ => rfl
  | .unify t u G, h => by
    simp only [Goal.ren]
    rw [Term.ren_congr₂ t (fun _ _ => rfl) (fun n hn => h n (by simp [Goal.names, hn])),
      Term.ren_congr₂ u (fun _ _ => rfl) (fun n hn => h n (by simp [Goal.names, hn])),
      Goal.ren_names_congr G (fun n hn => h n (by simp [Goal.names, hn]))]
  | .call _ ū G, h | .neg _ ū G, h => by
    simp only [Goal.ren]
    rw [Term.map_ren_names_congr (ts := ū) (fun n hn => h n (by simp [Goal.names, hn])),
      Goal.ren_names_congr G (fun n hn => h n (by simp [Goal.names, hn]))]
  | .ex _ _ G, h => by simp only [Goal.ren]; rw [Goal.ren_names_congr G h]
  | .agg _ d _ _ ū G, h => by
    simp only [Goal.ren]
    rw [Term.ren_congr₂ d (fun _ _ => rfl) (fun n hn => h n (by simp [Goal.names, hn])),
      Term.map_ren_names_congr (ts := ū) (fun n hn => h n (by simp [Goal.names, hn])),
      Goal.ren_names_congr G (fun n hn => h n (by simp [Goal.names, hn]))]

theorem Cap.ren_names_congr {ρ ν ν' : Ren} (w : Cap) (h : ∀ n, n ∈ w.names → ν.f n = ν'.f n) : w.ren ρ ν = w.ren ρ ν' := by
  cases w with
  | fut φ => exact congrArg Cap.fut (h φ (by simp [Cap.names]))
  | pvar y => rfl

theorem Cap.map_ren_names_congr {ρ ν ν' : Ren} : ∀ ws : List Cap, (∀ n, n ∈ Cap.namesL ws → ν.f n = ν'.f n) →
    ws.map (Cap.ren ρ ν) = ws.map (Cap.ren ρ ν')
  | [], _ => rfl
  | w :: ws, h => by
    simp only [List.map_cons]
    rw [Cap.ren_names_congr w (fun n hn => h n (by simp [Cap.namesL, hn])),
      Cap.map_ren_names_congr ws (fun n hn => h n (by simp [Cap.namesL, hn]))]

theorem Actual.map_ren_names_congr {ρ ν ν' : Ren} : ∀ es : List Actual, (∀ n, n ∈ Actual.namesL es → ν.f n = ν'.f n) →
    es.map (Actual.ren ρ ν) = es.map (Actual.ren ρ ν')
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons]
    rw [Actual.map_ren_names_congr es (fun n hn => h n (by simp [Actual.namesL, hn]))]
    congr 1
    cases e with
    | tm t => exact congrArg Actual.tm (Term.ren_congr₂ t (fun _ _ => rfl) (fun n hn => h n (by simp [Actual.namesL, Actual.names, hn])))
    | cap w => exact congrArg Actual.cap (Cap.ren_names_congr w (fun n hn => h n (by simp [Actual.namesL, Actual.names, hn])))

theorem Action.ren_names_congr {ρ ν ν' : Ren} (a : Action) (h : ∀ n, n ∈ a.names → ν.f n = ν'.f n) : a.ren ρ ν = a.ren ρ ν' := by
  have ht : ∀ t : Term, (∀ n, n ∈ t.names → n ∈ a.names) → t.ren ρ ν = t.ren ρ ν' := fun t hs =>
    Term.ren_congr₂ t (fun _ _ => rfl) (fun n hn => h n (hs n hn))
  cases a with
  | send k t | unify k t => simp only [Action.ren]; rw [ht k (fun n hn => by simp [Action.names, hn]), ht t (fun n hn => by simp [Action.names, hn])]
  | recv k x | wait k x => simp only [Action.ren]; rw [ht k (fun n hn => by simp [Action.names, hn])]
  | bind w t =>
    simp only [Action.ren]
    rw [Cap.ren_names_congr w (fun n hn => h n (by simp [Action.names, hn])), ht t (fun n hn => by simp [Action.names, hn])]
  | call q es | spawn q es =>
    simp only [Action.ren]; rw [Actual.map_ren_names_congr es (fun n hn => h n (by simp [Action.names, hn]))]
  | once p ū => simp only [Action.ren]; rw [Term.map_ren_names_congr (ts := ū) (fun n hn => h n (by simp [Action.names, hn]))]
  | all kd d t p ū =>
    simp only [Action.ren]
    rw [ht d (fun n hn => by simp [Action.names, hn]), ht t (fun n hn => by simp [Action.names, hn]),
      Term.map_ren_names_congr (ts := ū) (fun n hn => h n (by simp [Action.names, hn]))]
  | sendc k t ws =>
    simp only [Action.ren]
    rw [ht k (fun n hn => by simp [Action.names, hn]), ht t (fun n hn => by simp [Action.names, hn]),
      Cap.map_ren_names_congr ws (fun n hn => h n (by simp [Action.names, hn]))]
  | group w q es =>
    simp only [Action.ren]
    rw [Cap.ren_names_congr w (fun n hn => h n (by simp [Action.names, hn])),
      Actual.map_ren_names_congr es (fun n hn => h n (by simp [Action.names, hn]))]

/-- On the free names and the binders. -/
theorem Proc.ren_names_congr {ρ ν ν' : Ren} : ∀ P : Proc, (∀ n, n ∈ P.fn ∨ n ∈ P.bn → ν.f n = ν'.f n) → P.ren ρ ν = P.ren ρ ν'
  | .nil, _ => rfl
  | .act a P, h => by
    simp only [Proc.ren]
    rw [Action.ren_names_congr a (fun n hn => h n (.inl (by simp [Proc.fn, hn]))),
      Proc.ren_names_congr P (fun n hn => h n (hn.imp (fun hn => by simp [Proc.fn, hn]) (fun hn => by simp [Proc.bn, hn])))]
  | .ite _ ū P Q, h => by
    simp only [Proc.ren]
    rw [Term.map_ren_names_congr (ts := ū) (fun n hn => h n (.inl (by simp [Proc.fn, hn]))),
      Proc.ren_names_congr P (fun n hn => h n (hn.imp (fun hn => by simp [Proc.fn, hn]) (fun hn => by simp [Proc.bn, hn]))),
      Proc.ren_names_congr Q (fun n hn => h n (hn.imp (fun hn => by simp [Proc.fn, hn]) (fun hn => by simp [Proc.bn, hn])))]
  | .par P Q, h => by
    simp only [Proc.ren]
    rw [Proc.ren_names_congr P (fun n hn => h n (hn.imp (fun hn => by simp [Proc.fn, hn]) (fun hn => by simp [Proc.bn, hn]))),
      Proc.ren_names_congr Q (fun n hn => h n (hn.imp (fun hn => by simp [Proc.fn, hn]) (fun hn => by simp [Proc.bn, hn])))]
  | .newc c _ _ P, h => by
    simp only [Proc.ren]
    rw [h c (.inr (by simp [Proc.bn])), Proc.ren_names_congr P (fun n hn => ?_)]
    by_cases e : n = c
    · subst e; exact h n (.inr (by simp [Proc.bn]))
    · exact h n (hn.imp (fun hn => by simp [Proc.fn, hn, e]) (fun hn => by simp [Proc.bn, hn]))
  | .newf c _ P, h => by
    simp only [Proc.ren]
    rw [h c (.inr (by simp [Proc.bn])), Proc.ren_names_congr P (fun n hn => ?_)]
    by_cases e : n = c
    · subst e; exact h n (.inr (by simp [Proc.bn]))
    · exact h n (hn.imp (fun hn => by simp [Proc.fn, hn, e]) (fun hn => by simp [Proc.bn, hn]))
  | .ex _ _ P, h => by simp only [Proc.ren]; rw [Proc.ren_names_congr P h]
  | .recvc k _ _ P, h => by
    simp only [Proc.ren]
    rw [Term.ren_congr₂ k (fun _ _ => rfl) (fun n hn => h n (.inl (by simp [Proc.fn, hn]))),
      Proc.ren_names_congr P (fun n hn => h n (hn.imp (fun hn => by simp [Proc.fn, hn]) (fun hn => by simp [Proc.bn, hn])))]
  | .on k _ _ P Q, h => by
    simp only [Proc.ren]
    rw [Term.ren_congr₂ k (fun _ _ => rfl) (fun n hn => h n (.inl (by simp [Proc.fn, hn]))),
      Proc.ren_names_congr P (fun n hn => h n (hn.imp (fun hn => by simp [Proc.fn, hn]) (fun hn => by simp [Proc.bn, hn]))),
      Proc.ren_names_congr Q (fun n hn => h n (hn.imp (fun hn => by simp [Proc.fn, hn]) (fun hn => by simp [Proc.bn, hn])))]
  | .newce c cp cm _ _ P, h => by
    simp only [Proc.ren]
    rw [h c (.inr (by simp [Proc.bn])), h cp (.inr (by simp [Proc.bn])), h cm (.inr (by simp [Proc.bn])),
      Proc.ren_names_congr P (fun n hn => ?_)]
    by_cases e : n = c ∨ n = cp ∨ n = cm
    · exact h n (.inr (by rcases e with e | e | e <;> simp [Proc.bn, e]))
    · simp only [not_or] at e
      exact h n (hn.imp (fun hn => by simp [Proc.fn, hn, e]) (fun hn => by simp [Proc.bn, hn]))

/-! ### The renaming of a task, chosen -/

/-- **The renaming of a task can be `ν` on any names that are no binders of it**, if their images are no binders of the other. -/
theorem Task.Same.choose {ν : Ren} {t t' : Task} (h : t.Same ν t') (N : List Name) (hf : ∀ b, b ∈ t.proc.bn → b ∉ t.proc.fn)
    (hN : ∀ b, b ∈ t.proc.bn → b ∉ N) (hN' : ∀ b, b ∈ t'.proc.bn → ∀ n, n ∈ N → ν.f n ≠ b) :
    ∃ ρ β : Ren, (∀ n, n ∈ t.proc.fn ∨ n ∈ N → β.f n = ν.f n) ∧ t'.proc = t.proc.ren ρ β ∧ t.st.Same ρ ν t'.st := by
  obtain ⟨ρ, β, hβ, hp, hs⟩ := h
  let f : Nat → Nat := fun n => if n ∈ t.proc.bn then β.f n else ν.f n
  have hb : ∀ n, n ∈ t.proc.bn → f n = β.f n := fun n hn => ite_eq_left hn
  have hnb : ∀ n, n ∉ t.proc.bn → f n = ν.f n := fun n hn => ite_eq_right hn
  let A := t.proc.bn ++ (t.proc.fn ++ N)
  have mixed : ∀ b n, b ∈ t.proc.bn → n ∉ t.proc.bn → n ∈ A → β.f b ≠ ν.f n := by
    intro b n hbm hnm hnA e
    rcases List.mem_append.mp hnA with h₁ | h₁
    · exact hnm h₁
    · rcases List.mem_append.mp h₁ with h₁ | h₁
      · rw [← hβ n h₁] at e
        exact hnm (β.f_inj e ▸ hbm)
      · exact hN' (β.f b) (by rw [hp, Proc.bn_ren]; exact List.mem_map_of_mem hbm) n h₁ e.symm
  obtain ⟨β', hβ', _⟩ := Ren.extend f (A ++ A.map f) A (fun a ha b hb' e => by
    by_cases h₁ : a ∈ t.proc.bn <;> by_cases h₂ : b ∈ t.proc.bn
    · rw [hb a h₁, hb b h₂] at e; exact β.f_inj e
    · rw [hb a h₁, hnb b h₂] at e; exact absurd e (mixed a b h₁ h₂ hb')
    · rw [hnb a h₁, hb b h₂] at e; exact absurd e.symm (mixed b a h₂ h₁ ha)
    · rw [hnb a h₁, hnb b h₂] at e; exact ν.f_inj e)
    (fun a ha => ⟨List.mem_append_left _ ha, List.mem_append_right _ (List.mem_map_of_mem ha)⟩)
  refine ⟨ρ, β', fun n hn => ?_, ?_, hs⟩
  · have hnA : n ∈ A := List.mem_append_right _ (List.mem_append.mpr hn)
    rw [hβ' n hnA]
    exact hnb n (fun hb => hn.elim (hf n hb) (hN n hb))
  · rw [hp]
    refine Proc.ren_names_congr _ (fun n hn => ?_)
    by_cases h₁ : n ∈ t.proc.bn
    · rw [hβ' n (List.mem_append_left _ h₁), hb n h₁]
    · have h₂ := hn.resolve_right h₁
      rw [hβ' n (List.mem_append_right _ (List.mem_append_left _ h₂)), hnb n h₁, hβ n h₂]

/-! ### Names that are allocated -/

/-- `n` is allocated: a future, a channel, an end or a channel of `Ext`. -/
def Alloc13 (P : Program) (S : State13) (n : Name) : Prop := S.Φ n ≠ none ∨ S.M n ≠ none ∨ S.IsEnd n ∨ P.D.ext n ≠ none

theorem unalloc_iff {P : Program} {S : State13} {n : Name} : Unalloc13 P S n ↔ ¬ Alloc13 P S n := by
  unfold Unalloc13 Alloc13
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩ (h | h | h | h)
    · exact h h₁
    · exact h h₂
    · exact h₃ h
    · exact h h₄
  · intro h
    refine ⟨?_, ?_, fun hn => h (.inr (.inr (.inl hn))), ?_⟩
    · exact Classical.byContradiction fun hn => h (.inl hn)
    · exact Classical.byContradiction fun hn => h (.inr (.inl hn))
    · exact Classical.byContradiction fun hn => h (.inr (.inr (.inr hn)))

theorem Iso.alloc {P : Program} {d : Maps} {S S' : State13} (h : Iso P.D d S S') {n : Name} (hn : Alloc13 P S n) :
    Alloc13 P S' (d.ν.f n) := by
  rcases hn with hn | hn | hn | hn
  · refine .inl ?_; rw [h.Φ]; cases e : S.Φ n with
    | none => exact absurd e hn
    | some _ => exact Option.some_ne_none _
  · refine .inr (.inl ?_); rw [h.M]; cases e : S.M n with
    | none => exact absurd e hn
    | some _ => exact Option.some_ne_none _
  · exact .inr (.inr (.inl (h.isEnd hn)))
  · exact .inr (.inr (.inr (by rw [h.ext n hn]; exact hn)))

theorem Iso.alloc_iff {P : Program} {d : Maps} {S S' : State13} (h : Iso P.D d S S') {n : Name} :
    Alloc13 P S' (d.ν.f n) ↔ Alloc13 P S n :=
  ⟨fun hn => by have := h.symm.alloc hn; rwa [d.inv_ν] at this, h.alloc⟩

/-- Every name that occurs anywhere in the state is allocated. -/
structure State13.Tidy (P : Program) (S : State13) : Prop where
  fn : ∀ i t, S.T i = some t → ∀ n, n ∈ t.proc.fn → Alloc13 P S n
  waitf : ∀ i Q φ, S.T i = some ⟨Q, .waitf φ⟩ → Alloc13 P S φ
  waitc : ∀ i Q c, S.T i = some ⟨Q, .waitc c⟩ → Alloc13 P S c
  blk : ∀ i Q c, S.T i = some ⟨Q, .blk c⟩ → Alloc13 P S c
  stack : ∀ i Q Ξ A, S.T i = some ⟨Q, .srch Ξ A⟩ →
    (∀ b, b ∈ Ξ → ∀ n, n ∈ Term.namesL b.1 ∨ n ∈ b.2.names → Alloc13 P S n) ∧ ∀ n, n ∈ Term.namesL A → Alloc13 P S n
  val : ∀ φ v, S.Φ φ = some (.val v) → ∀ n, n ∈ v.names → Alloc13 P S n
  msg : ∀ c mb m, S.M c = some mb → m ∈ mb.q → ∀ n, n ∈ m.v.names ++ m.caps → Alloc13 P S n
  cap : ∀ g ge, S.G g = some ge → Alloc13 P S ge.cap

theorem Stack.Same.congr {ν ν' : Ren} : ∀ {Ξ Ξ' : Stack}, Stack.Same ν Ξ Ξ' →
    (∀ b, b ∈ Ξ → ∀ n, n ∈ Term.namesL b.1 ∨ n ∈ b.2.names → ν'.f n = ν.f n) → Stack.Same ν' Ξ Ξ'
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | b :: _, _ :: _, ⟨⟨π, e⟩, h⟩, hn =>
    ⟨⟨π, e.trans (Prod.ext (Term.map_ren_names_congr (fun n hn' => (hn b List.mem_cons_self n (.inl hn')).symm))
        (Goal.ren_names_congr b.2 (fun n hn' => (hn b List.mem_cons_self n (.inr hn')).symm)))⟩,
      Stack.Same.congr h (fun b hb => hn b (List.mem_cons_of_mem _ hb))⟩

theorem FutVal.ren_congr {ν ν' : Ren} {f : FutVal} (h : ∀ v, f = .val v → ∀ n, n ∈ v.names → ν'.f n = ν.f n) : f.ren ν = f.ren ν' := by
  cases f with
  | val v => exact congrArg FutVal.val (Term.ren_congr₂ v (fun _ _ => rfl) (fun n hn => (h v rfl n hn).symm))
  | _ => rfl

theorem MBox.ren_congr {ν ν' : Ren} {mb : MBox} (h : ∀ m, m ∈ mb.q → ∀ n, n ∈ m.v.names ++ m.caps → ν'.f n = ν.f n)
    (he : ∀ cp cm, mb.ends = some (cp, cm) → ν'.f cp = ν.f cp ∧ ν'.f cm = ν.f cm) : mb.ren ν = mb.ren ν' := by
  unfold MBox.ren
  congr 1
  · refine List.map_congr_left (fun m hm => ?_)
    unfold Msg.ren
    congr 1
    · exact Term.ren_congr₂ m.v (fun _ _ => rfl) (fun n hn => (h m hm n (List.mem_append_left _ hn)).symm)
    · exact List.map_congr_left (fun n hn => (h m hm n (List.mem_append_right _ hn)).symm)
  · cases e : mb.ends with
    | none => rfl
    | some p => obtain ⟨h₁, h₂⟩ := he p.1 p.2 e; simp only [Option.map_some, h₁, h₂]

/-- **The renaming can be changed where nothing is allocated.** -/
theorem Iso.change {P : Program} {d : Maps} {S S' : State13} (h : Iso P.D d S S') (hS : S.Tidy P) {ν' : Ren}
    (hν : ∀ n, Alloc13 P S n → ν'.f n = d.ν.f n) : Iso P.D { d with ν := ν' } S S' := by
  -- what is not allocated in `S` goes to what is not allocated in `S'`
  have hun : ∀ n, ¬ Alloc13 P S n → ¬ Alloc13 P S' (ν'.f n) := by
    intro n hn hn'
    have h₁ := h.symm.alloc hn'
    have h₂ : ν'.f (d.inv.ν.f (ν'.f n)) = ν'.f n := by
      rw [hν _ h₁]; exact d.ν.fg _
    rw [ν'.f_inj h₂] at h₁
    exact hn h₁
  refine ⟨fun n hn => ?_, fun φ => ?_, fun c => ?_, fun i => ?_, fun g => ?_, h.grp⟩
  · show ν'.f n = n
    rw [hν n (.inr (.inr (.inr hn))), h.ext n hn]
  · show S'.Φ (ν'.f φ) = (S.Φ φ).map (FutVal.ren ν')
    cases e : S.Φ φ with
    | none =>
      by_cases ha : Alloc13 P S φ
      · rw [hν φ ha, h.Φ, e]; rfl
      · exact (unalloc_iff.mpr (hun φ ha)).1
    | some f =>
      rw [hν φ (.inl (by rw [e]; exact Option.some_ne_none _)), h.Φ, e]
      exact congrArg some (FutVal.ren_congr (fun v hv n hn => hν n (hS.val φ v (by rw [e, hv]) n hn)))
  · show S'.M (ν'.f c) = (S.M c).map (MBox.ren ν')
    cases e : S.M c with
    | none =>
      by_cases ha : Alloc13 P S c
      · rw [hν c ha, h.M, e]; rfl
      · exact (unalloc_iff.mpr (hun c ha)).2.1
    | some mb =>
      rw [hν c (.inr (.inl (by rw [e]; exact Option.some_ne_none _))), h.M, e]
      refine congrArg some (MBox.ren_congr (fun m hm n hn => hν n (hS.msg c mb m e hm n hn)) (fun cp cm he => ?_))
      exact ⟨hν cp (.inr (.inr (.inl ⟨c, mb, e, cp, cm, he, .inl rfl⟩))), hν cm (.inr (.inr (.inl ⟨c, mb, e, cp, cm, he, .inr rfl⟩)))⟩
  · show Option.Rel (Task.Same ν') (S.T i) (S'.T (d.π.f i))
    have hT := h.T i
    generalize S'.T (d.π.f i) = o at hT
    cases e : S.T i with
    | none => rw [e] at hT; cases hT; exact .none
    | some t =>
      rw [e] at hT
      cases hT with
      | @some _ t' hr =>
        refine .some ?_
        obtain ⟨ρ, β, hβ, hp, hs⟩ := hr
        refine ⟨ρ, β, fun n hn => by rw [hβ n hn, hν n (hS.fn i t e n hn)], hp, ?_⟩
        obtain ⟨Q, s⟩ := t
        obtain ⟨Q', s'⟩ := t'
        cases s <;> cases s' <;> first | exact hs.elim | skip
        · trivial
        · rename_i Ξ A Ξ' A'
          obtain ⟨h₁, h₂⟩ := hS.stack i Q Ξ A e
          exact ⟨hs.1.congr (fun b hb n hn => hν n (h₁ b hb n hn)),
            hs.2.trans (Term.map_ren_names_congr (fun n hn => (hν n (h₂ n hn)).symm))⟩
        · exact Eq.trans hs (hν _ (hS.waitf i Q _ e)).symm
        · exact Eq.trans hs (hν _ (hS.waitc i Q _ e)).symm
        · exact Eq.trans hs (hν _ (hS.blk i Q _ e)).symm
  · show S'.G (d.γ.f g) = (S.G g).map (GEntry.ren d.γ ν')
    rw [h.G]
    cases e : S.G g with
    | none => rfl
    | some ge =>
      simp only [Option.map_some, GEntry.ren]
      rw [hν _ (hS.cap g ge e)]

/-- **In a well-typed state every name that occurs is allocated.** -/
theorem WTW13U.tidy {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx} (hP : P.Ok) (h : WTW13U P Δ S Pis) : S.Tidy P := by
  have dom : ∀ n, Δ n ≠ none → Alloc13 P S n := fun n hn => (h.dom n).mp hn
  have hfn : ∀ i t, S.T i = some t → ∀ n, n ∈ t.proc.fn → Alloc13 P S n := fun i t hi n hn => dom n (h.fn_dom hi n hn)
  refine ⟨hfn, fun i Q φ hi => ?_, fun i Q c hi => ?_, fun i Q c hi => ?_, fun i Q Ξ A hi => ?_, fun φ v hφ n hn => ?_,
    fun c mb m hc hm n hn => ?_, fun g ge hg => ?_⟩
  · obtain ⟨x, Q', e⟩ := (h.tasks i _ hi).coh
    have e : Q = .act (.wait (.name φ) x) Q' := e
    exact hfn i _ hi φ (by show φ ∈ Q.fn; rw [e]; simp [Proc.fn, Action.names, Term.names])
  · obtain ⟨mb, hc, _⟩ := (h.tasks i _ hi).coh
    exact .inr (.inl (by rw [hc]; exact Option.some_ne_none _))
  · obtain ⟨mb, hc, _⟩ := (h.tasks i _ hi).coh
    exact .inr (.inl (by rw [hc]; exact Option.some_ne_none _))
  · have ht := h.tasks i _ hi
    obtain ⟨Γ, hU, hty⟩ := ht.proc
    obtain ⟨p, ū, ot, Y, hq, htrav, _⟩ := ht.inv Ξ A rfl
    obtain ⟨hb, _⟩ := trav_names hP (hq.realized hU hty) htrav
    have lift : ∀ n, QNames P ū n → Alloc13 P S n := by
      rintro n (h' | h')
      · exact hfn i _ hi n (hq.names.1 n h')
      · exact .inr (.inr (.inr h'))
    refine ⟨fun b hb' n hn => lift n (hn.elim ((hb b hb').1 n) ((hb b hb').2 n)), fun n hn => ?_⟩
    have key : ∀ {ts : List Term}, n ∈ Term.namesL ts → ∃ t, t ∈ ts ∧ n ∈ t.names := by
      intro ts
      induction ts with
      | nil => intro hn; cases hn
      | cons t ts ih =>
        intro hn
        rcases List.mem_append.mp hn with hn | hn
        · exact ⟨t, List.mem_cons_self, hn⟩
        · obtain ⟨u, hu, hn⟩ := ih hn; exact ⟨u, List.mem_cons_of_mem _ hu, hn⟩
    obtain ⟨a, ha, hn⟩ := key hn
    rcases ((h.namesOk hP).srch i Q Ξ A hi).2 a ha n hn with h' | h'
    · exact hfn i _ hi n h'
    · exact .inr (.inr (.inr h'))
  · obtain ⟨τ, _, hv⟩ := h.store φ _ hφ
    exact dom n ((hv v rfl).names_dom n hn)
  · rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨_, _, _, _, _, hq⟩ := h.mbox c mb hc
      exact dom n ((hq m hm).1.names_dom n hn)
    · exact .inl (by rw [h.msgOwn n ⟨c, mb, m, hc, hm, hn⟩]; exact Option.some_ne_none _)
  · exact .inl (by rw [h.grpOwn _ ⟨g, ge, hg, rfl⟩]; exact Option.some_ne_none _)

/-- And no two groups have the same capability. -/
theorem WTW13U.capsApart {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx} (h : WTW13U P Δ S Pis) : CapsApart S :=
  fun g g' ge ge' hg hg' _ _ e => h.gg g g' ge ge' hg hg' e

/-- The binders of a task are not allocated. -/
theorem WTW13U.bn_unalloc {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx} (h : WTW13U P Δ S Pis) {i : Ident} {t : Task}
    (hi : S.T i = some t) {b : Name} (hb : b ∈ t.proc.bn) : ¬ Alloc13 P S b := by
  obtain ⟨Γ, _, hty⟩ := (h.tasks i t hi).proc
  exact fun hn => (h.dom b).mpr hn (hty.bn_fresh b hb)

end StreamLog
