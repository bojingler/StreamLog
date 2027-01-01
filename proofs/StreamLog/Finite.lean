/-
StreamLog v0.13.14, §3.1: **states as finite lists, and settling as a function that computes**.

A state of §3 is a handful of finite maps. In the development they are functions, so that no lemma has to speak of
representations; to compute with them they are lists here (`FState`), and `FState.den` says which state a list means.

Settling asks which channels are abandoned and which groups have a member, and that asks what is reachable. `reachF` follows
the names in rounds and answers only if the last round has found nothing new, so it is right without a bound on the rounds
(`reachF_iff`). `settleF` settles (`settleF_den`). It answers nothing where two groups without a member hold one capability,
which Theorem 3 excludes in a well-typed state, and where the rule would leave a choice.
-/
import StreamLog.Dynamic13
import StreamLog.Values

namespace StreamLog

/-! ### Finite maps -/

/-- The list without `n`. -/
def dropL {α : Type} (l : List (Nat × α)) (n : Nat) : List (Nat × α) := l.filter (fun p => p.1 ≠ n)

theorem lookup_dropL {α : Type} (l : List (Nat × α)) (n : Nat) :
    (fun k => (dropL l n).lookup k) = setAt (fun k => l.lookup k) n none := by
  funext k
  unfold dropL setAt
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨m, a⟩ := p
    by_cases hm : m = n
    · subst hm
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, ih]
      by_cases hk : k = m
      · simp [hk]
      · have : (k == m) = false := by simpa using hk
        simp [hk, List.lookup_cons, this]
    · simp only [ne_eq, hm, not_false_eq_true, decide_true, List.filter_cons_of_pos, List.lookup_cons]
      by_cases hkm : k = m
      · subst hkm; simp [hm]
      · have : (k == m) = false := by simpa using hkm
        simp only [this]
        exact ih

/-- The list with `a` for `n`. -/
def setL {α : Type} (l : List (Nat × α)) (n : Nat) (a : α) : List (Nat × α) := (n, a) :: dropL l n

theorem lookup_setL {α : Type} (l : List (Nat × α)) (n : Nat) (a : α) :
    (fun k => (setL l n a).lookup k) = setAt (fun k => l.lookup k) n (some a) := by
  funext k
  have hd := congrFun (lookup_dropL l n) k
  unfold setL
  rw [List.lookup_cons]
  by_cases h : k = n
  · subst h; simp [setAt]
  · have : (k == n) = false := by simpa using h
    rw [this]
    show (dropL l n).lookup k = _
    rw [hd]
    simp [setAt, h]

theorem key_of_lookup {α : Type} {l : List (Nat × α)} {n : Nat} {a : α} (h : l.lookup n = some a) :
    n ∈ l.map Prod.fst := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨m, b⟩ := p
    rw [List.lookup_cons] at h
    by_cases e : n = m
    · subst e; exact List.mem_cons_self
    · have : (n == m) = false := by simpa using e
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-! ### States -/

/-- A state as lists: futures, channels, tasks with their groups, groups. -/
structure FState where
  Φ : List (Name × FutVal)
  M : List (Name × MBox)
  T : List (Ident × Task)
  G : List (GName × GEntry)
  grp : List (Ident × GName)

/-- The state that the lists mean. -/
def FState.den (S : FState) : State13 where
  Φ := fun φ => S.Φ.lookup φ
  M := fun c => S.M.lookup c
  T := fun i => S.T.lookup i
  G := fun g => S.G.lookup g
  grp := fun i => S.grp.lookup i

/-! ### What is reachable -/

/-- The names that a message holds. -/
def Msg.held (m : Msg) : List Name := m.v.names ++ m.caps

/-- What one round adds to the names `R`: what the values of their futures hold, and the messages of the channels whose name or
receive end is among them. -/
def FState.round (S : FState) (R : List Name) : List Name :=
  R.flatMap (fun n =>
    (match S.Φ.lookup n with | some (.val v) => v.names | _ => []) ++
    (match S.M.lookup n with | some mb => mb.q.flatMap Msg.held | none => [])) ++
  (S.M.map Prod.fst).flatMap (fun c =>
    match S.M.lookup c with
    | some mb => match mb.ends with
      | some (_, cm) => if cm ∈ R then mb.q.flatMap Msg.held else []
      | none => []
    | none => [])

/-- The names of the processes. -/
def FState.procNames (S : FState) : List Name :=
  (S.T.map Prod.fst).flatMap (fun i => match S.T.lookup i with | some t => t.proc.fn | none => [])

/-- Rounds, at most `n`, until one finds nothing new. -/
def FState.close (S : FState) : Nat → List Name → Option (List Name)
  | 0, _ => none
  | n + 1, R =>
    let new := (S.round R).filter (fun m => m ∉ R)
    if new = [] then some R else S.close n (R ++ new)

/-- The reachable names. -/
def FState.reachF (S : FState) : Option (List Name) :=
  S.close (S.Φ.length + S.M.length + 2) S.procNames

theorem FState.mem_procNames {S : FState} {n : Name} :
    n ∈ S.procNames ↔ ∃ i t, S.den.T i = some t ∧ n ∈ t.proc.fn := by
  unfold FState.procNames
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, h⟩
    split at h
    · rename_i t ht; exact ⟨i, t, ht, h⟩
    · cases h
  · rintro ⟨i, t, ht, h⟩
    have ht' : S.T.lookup i = some t := ht
    exact ⟨i, key_of_lookup ht', by rw [ht']; exact h⟩

theorem FState.mem_round {S : FState} {R : List Name} {n : Name} :
    n ∈ S.round R ↔
      (∃ φ v, φ ∈ R ∧ S.den.Φ φ = some (.val v) ∧ n ∈ v.names) ∨
      (∃ c mb m, c ∈ R ∧ S.den.M c = some mb ∧ m ∈ mb.q ∧ n ∈ m.v.names ++ m.caps) ∨
      ∃ c mb cp cm m, cm ∈ R ∧ S.den.M c = some mb ∧ mb.ends = some (cp, cm) ∧ m ∈ mb.q ∧
        n ∈ m.v.names ++ m.caps := by
  unfold FState.round
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨c, _, h⟩)
    · rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i v hv; exact .inl ⟨k, v, hk, hv, h⟩
        · cases h
      · split at h
        · rename_i mb hmb
          obtain ⟨m, hm, hn⟩ := List.mem_flatMap.mp h
          exact .inr (.inl ⟨k, mb, m, hk, hmb, hm, hn⟩)
        · cases h
    · split at h
      · rename_i mb hmb
        split at h
        · rename_i cp cm he
          split at h
          · rename_i hcm
            obtain ⟨m, hm, hn⟩ := List.mem_flatMap.mp h
            exact .inr (.inr ⟨c, mb, cp, cm, m, hcm, hmb, he, hm, hn⟩)
          · cases h
        · cases h
      · cases h
  · rintro (⟨φ, v, hφ, hv, hn⟩ | ⟨c, mb, m, hc, hmb, hm, hn⟩ | ⟨c, mb, cp, cm, m, hcm, hmb, he, hm, hn⟩)
    · have hv' : S.Φ.lookup φ = some (.val v) := hv
      exact .inl ⟨φ, hφ, List.mem_append_left _ (by rw [hv']; exact hn)⟩
    · have hmb' : S.M.lookup c = some mb := hmb
      exact .inl ⟨c, hc, List.mem_append_right _ (by
        rw [hmb']; exact List.mem_flatMap.mpr ⟨m, hm, hn⟩)⟩
    · have hmb' : S.M.lookup c = some mb := hmb
      refine .inr ⟨c, key_of_lookup hmb', ?_⟩
      rw [hmb']
      simp only [he, hcm, ite_true]
      exact List.mem_flatMap.mpr ⟨m, hm, hn⟩

theorem FState.close_sound {S : FState} : ∀ (n : Nat) (R R' : List Name),
    (∀ k, k ∈ R → Reach S.den k) → S.close n R = some R' →
      (∀ k, k ∈ R' → Reach S.den k) ∧ (∀ k, k ∈ R → k ∈ R') ∧ ∀ k, k ∈ S.round R' → k ∈ R'
  | 0, _, _, _, h => by cases h
  | n + 1, R, R', hR, h => by
    unfold FState.close at h
    dsimp only at h
    split at h
    · rename_i hnew
      cases h
      refine ⟨hR, fun _ h => h, fun k hk => ?_⟩
      have := List.filter_eq_nil_iff.mp hnew k hk
      simpa using this
    · have hstep : ∀ k, k ∈ R ++ (S.round R).filter (fun m => m ∉ R) → Reach S.den k := by
        intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact hR k hk
        · rcases FState.mem_round.mp (List.mem_filter.mp hk).1 with
            ⟨φ, v, hφ, hv, hn⟩ | ⟨c, mb, m, hc, hmb, hm, hn⟩ | ⟨c, mb, cp, cm, m, hcm, hmb, he, hm, hn⟩
          · exact .fut (hR φ hφ) hv hn
          · exact .msgC (hR c hc) hmb hm hn
          · exact .msgM (hR cm hcm) hmb he hm hn
      obtain ⟨h₁, h₂, h₃⟩ := FState.close_sound n _ R' hstep h
      exact ⟨h₁, fun k hk => h₂ k (List.mem_append_left _ hk), h₃⟩

/-- **What `reachF` lists is what is reachable** (§3.1). -/
theorem FState.reachF_iff {S : FState} {R : List Name} (h : S.reachF = some R) (n : Name) :
    n ∈ R ↔ Reach S.den n := by
  have hp : ∀ k, k ∈ S.procNames → Reach S.den k := by
    intro k hk
    obtain ⟨i, t, ht, hn⟩ := FState.mem_procNames.mp hk
    exact .proc ht hn
  obtain ⟨h₁, h₂, h₃⟩ := FState.close_sound _ _ _ hp h
  refine ⟨h₁ n, fun hr => ?_⟩
  induction hr with
  | proc ht hn => exact h₂ _ (FState.mem_procNames.mpr ⟨_, _, ht, hn⟩)
  | fut _ hv hn ih => exact h₃ _ (FState.mem_round.mpr (.inl ⟨_, _, ih, hv, hn⟩))
  | msgC _ hmb hm hn ih => exact h₃ _ (FState.mem_round.mpr (.inr (.inl ⟨_, _, _, ih, hmb, hm, hn⟩)))
  | msgM _ hmb he hm hn ih =>
    exact h₃ _ (FState.mem_round.mpr (.inr (.inr ⟨_, _, _, _, _, ih, hmb, he, hm, hn⟩)))

/-! ### Abandoned and closed channels -/

/-- Neither `c` nor its receive end is among the reachable names `R`. -/
def FState.abandonedF (S : FState) (R : List Name) (c : Name) : Bool :=
  match S.M.lookup c with
  | some mb => decide (c ∉ R) && (match mb.ends with | some (_, cm) => decide (cm ∉ R) | none => true)
  | none => false

/-- Neither `c` nor its send end is. -/
def FState.closedF (S : FState) (R : List Name) (c : Name) : Bool :=
  match S.M.lookup c with
  | some mb => decide (c ∉ R) && (match mb.ends with | some (cp, _) => decide (cp ∉ R) | none => true)
  | none => false

theorem FState.abandonedF_iff {S : FState} {R : List Name} (h : S.reachF = some R) (c : Name) :
    S.abandonedF R c = true ↔ Abandoned S.den c := by
  have hr := FState.reachF_iff h
  unfold FState.abandonedF Abandoned
  constructor
  · intro hb
    split at hb
    · rename_i mb hmb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      refine ⟨mb, hmb, fun hc => hb.1 ((hr c).mpr hc), fun cp cm he hcm => ?_⟩
      rw [he] at hb
      simp only [decide_eq_true_eq] at hb
      exact hb.2 ((hr cm).mpr hcm)
    · cases hb
  · rintro ⟨mb, hmb, hc, he⟩
    have hmb' : S.M.lookup c = some mb := hmb
    rw [hmb']
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun h => hc ((hr c).mp h), ?_⟩
    split
    · rename_i cp cm hends
      simp only [decide_eq_true_eq]
      exact fun h => he cp cm hends ((hr cm).mp h)
    · rfl

theorem FState.closedF_iff {S : FState} {R : List Name} (h : S.reachF = some R) (c : Name) :
    S.closedF R c = true ↔ Closed S.den c := by
  have hr := FState.reachF_iff h
  unfold FState.closedF Closed
  constructor
  · intro hb
    split at hb
    · rename_i mb hmb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      refine ⟨mb, hmb, fun hc => hb.1 ((hr c).mpr hc), fun cp cm he hcm => ?_⟩
      rw [he] at hb
      simp only [decide_eq_true_eq] at hb
      exact hb.2 ((hr cp).mpr hcm)
    · cases hb
  · rintro ⟨mb, hmb, hc, he⟩
    have hmb' : S.M.lookup c = some mb := hmb
    rw [hmb']
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun h => hc ((hr c).mp h), ?_⟩
    split
    · rename_i cp cm hends
      simp only [decide_eq_true_eq]
      exact fun h => he cp cm hends ((hr cp).mp h)
    · rfl

/-! ### What occurs in a state -/

/-- Every name that occurs in a process, a stored value or a queued message. -/
def FState.occursF (S : FState) : List Name :=
  S.procNames ++
  (S.Φ.map Prod.fst).flatMap (fun φ => match S.Φ.lookup φ with | some (.val v) => v.names | _ => []) ++
  (S.M.map Prod.fst).flatMap (fun c => match S.M.lookup c with | some mb => mb.q.flatMap Msg.held | none => [])

theorem FState.occursF_iff (S : FState) (n : Name) : n ∈ S.occursF ↔ Occurs S.den n := by
  unfold FState.occursF
  rw [List.mem_append, List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro ((h | ⟨φ, _, h⟩) | ⟨c, _, h⟩)
    · obtain ⟨i, t, ht, hn⟩ := FState.mem_procNames.mp h
      exact .proc ht hn
    · split at h
      · rename_i v hv; exact .fut hv h
      · cases h
    · split at h
      · rename_i mb hmb
        obtain ⟨m, hm, hn⟩ := List.mem_flatMap.mp h
        exact .msg hmb hm hn
      · cases h
  · intro h
    cases h with
    | proc ht hn => exact .inl (.inl (FState.mem_procNames.mpr ⟨_, _, ht, hn⟩))
    | @fut φ v _ hv hn =>
      have hv' : S.Φ.lookup φ = some (.val v) := hv
      exact .inl (.inr ⟨φ, key_of_lookup hv', by rw [hv']; exact hn⟩)
    | @msg c mb m _ hmb hm hn =>
      have hmb' : S.M.lookup c = some mb := hmb
      exact .inr ⟨c, key_of_lookup hmb', by rw [hmb']; exact List.mem_flatMap.mpr ⟨m, hm, hn⟩⟩

/-- `c` is plainly abandoned. -/
def FState.plainF (S : FState) (c : Name) : Bool :=
  match S.M.lookup c with
  | some mb => decide (c ∉ S.occursF) &&
      (match mb.ends with | some (_, cm) => decide (cm ∉ S.occursF) | none => true)
  | none => false

theorem FState.plainF_iff (S : FState) (c : Name) : S.plainF c = true ↔ PlainlyAbandoned S.den c := by
  have hr := FState.occursF_iff S
  unfold FState.plainF PlainlyAbandoned
  constructor
  · intro hb
    split at hb
    · rename_i mb hmb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      refine ⟨mb, hmb, fun hc => hb.1 ((hr c).mpr hc), fun cp cm he hcm => ?_⟩
      rw [he] at hb
      simp only [decide_eq_true_eq] at hb
      exact hb.2 ((hr cm).mpr hcm)
    · cases hb
  · rintro ⟨mb, hmb, hc, he⟩
    have hmb' : S.M.lookup c = some mb := hmb
    rw [hmb']
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun h => hc ((hr c).mp h), ?_⟩
    split
    · rename_i cp cm hends
      simp only [decide_eq_true_eq]
      exact fun h => he cp cm hends ((hr cm).mp h)
    · rfl

/-! ### Groups -/

/-- The groups from `g` upwards, if they are at most `n`. -/
def FState.up (S : FState) : Nat → GName → Option (List GName)
  | 0, _ => none
  | n + 1, g =>
    match S.G.lookup g with
    | some ge => match ge.parent with
      | some g' => (S.up n g').map (g :: ·)
      | none => some [g]
    | none => some [g]

theorem FState.up_iff {S : FState} : ∀ (n : Nat) (g : GName) (l : List GName), S.up n g = some l →
    ∀ h, h ∈ l ↔ Anc S.den g h
  | 0, _, _, e => by cases e
  | n + 1, g, l, e => by
    intro h
    unfold FState.up at e
    split at e
    · rename_i ge hge
      split at e
      · rename_i g' hp
        cases hu : S.up n g' with
        | none => rw [hu] at e; cases e
        | some l' =>
          rw [hu] at e
          cases e
          have ih := FState.up_iff n g' l' hu h
          constructor
          · intro hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact .refl _
            · exact .up hge hp (ih.mp hm)
          · intro ha
            cases ha with
            | refl => exact List.mem_cons_self
            | up h₁ h₂ h₃ =>
              have h₁' : S.G.lookup g = some _ := h₁
              rw [hge] at h₁'
              cases h₁'
              rw [hp] at h₂
              cases h₂
              exact List.mem_cons_of_mem _ (ih.mpr h₃)
      · rename_i hp
        cases e
        constructor
        · intro hm; rw [List.mem_singleton.mp hm]; exact .refl _
        · intro ha
          cases ha with
          | refl => exact List.mem_cons_self
          | up h₁ h₂ _ =>
            have h₁' : S.G.lookup g = some _ := h₁
            rw [hge] at h₁'
            cases h₁'
            rw [hp] at h₂
            cases h₂
    · rename_i hg
      cases e
      constructor
      · intro hm; rw [List.mem_singleton.mp hm]; exact .refl _
      · intro ha
        cases ha with
        | refl => exact List.mem_cons_self
        | up h₁ _ _ =>
          have h₁' : S.G.lookup g = some _ := h₁
          rw [hg] at h₁'
          cases h₁'

/-- The groups with a member, from the identities `is`. -/
def FState.membersOf (S : FState) : List Ident → Option (List GName)
  | [] => some []
  | i :: is =>
    match S.T.lookup i, S.grp.lookup i with
    | some _, some g =>
      match S.up (S.G.length + 1) g, S.membersOf is with
      | some l, some l' => some (l ++ l')
      | _, _ => none
    | _, _ => S.membersOf is

theorem FState.membersOf_iff {S : FState} : ∀ (is : List Ident) (l : List GName), S.membersOf is = some l →
    ∀ h, h ∈ l ↔ ∃ i t g, i ∈ is ∧ S.den.T i = some t ∧ S.den.grp i = some g ∧ Anc S.den g h
  | [], _, e => by cases e; simp
  | i :: is, l, e => by
    intro h
    unfold FState.membersOf at e
    split at e
    · rename_i t g ht hg
      split at e
      · rename_i l₁ l₂ h₁ h₂
        cases e
        have ih := FState.membersOf_iff is l₂ h₂ h
        rw [List.mem_append, FState.up_iff _ _ _ h₁ h, ih]
        constructor
        · rintro (ha | ⟨j, t', g', hj, hr⟩)
          · exact ⟨i, t, g, List.mem_cons_self, ht, hg, ha⟩
          · exact ⟨j, t', g', List.mem_cons_of_mem _ hj, hr⟩
        · rintro ⟨j, t', g', hj, h₃, h₄, ha⟩
          rcases List.mem_cons.mp hj with rfl | hj
          · have h₄' : S.grp.lookup j = some g' := h₄
            rw [hg] at h₄'
            cases h₄'
            exact .inl ha
          · exact .inr ⟨j, t', g', hj, h₃, h₄, ha⟩
      · cases e
    · rename_i hno
      rw [FState.membersOf_iff is l e h]
      constructor
      · rintro ⟨j, t', g', hj, hr⟩
        exact ⟨j, t', g', List.mem_cons_of_mem _ hj, hr⟩
      · rintro ⟨j, t', g', hj, h₃, h₄, ha⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (hno t' g' h₃ h₄).elim
        · exact ⟨j, t', g', hj, h₃, h₄, ha⟩

/-- The groups with a member. -/
def FState.membersF (S : FState) : Option (List GName) := S.membersOf (S.T.map Prod.fst)

theorem FState.membersF_iff {S : FState} {l : List GName} (h : S.membersF = some l) (g : GName) :
    g ∈ l ↔ HasMember S.den g := by
  rw [FState.membersOf_iff _ _ h g]
  constructor
  · rintro ⟨i, t, g', _, h₁, h₂, h₃⟩; exact ⟨i, t, g', h₁, h₂, h₃⟩
  · rintro ⟨i, t, g', h₁, h₂, h₃⟩
    exact ⟨i, t, g', key_of_lookup (l := S.T) h₁, h₁, h₂, h₃⟩

/-- Whether the group of the task has a mark. -/
def FState.doomedF (S : FState) (i : Ident) : Bool :=
  match S.grp.lookup i with
  | some g => match S.G.lookup g with
    | some ge => ge.mark.isSome
    | none => false
  | none => false

theorem FState.doomedF_iff (S : FState) (i : Ident) : S.doomedF i = true ↔ Doomed S.den i := by
  unfold FState.doomedF Doomed
  constructor
  · intro h
    split at h
    · rename_i g hg
      split at h
      · rename_i ge hge
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
        exact ⟨g, ge, e, hg, hge, he⟩
      · cases h
    · cases h
  · rintro ⟨g, ge, e, hg, hge, he⟩
    have hg' : S.grp.lookup i = some g := hg
    have hge' : S.G.lookup g = some ge := hge
    rw [hg']
    simp only [hge', he, Option.isSome_some]

/-! ### Settling -/

/-- The groups of the list without a member, each with its entry. -/
def FState.emptyOf (S : FState) (ms : List GName) : List (GName × GEntry) :=
  (S.G.map Prod.fst).filterMap (fun g =>
    if g ∈ ms then none else (S.G.lookup g).map (fun ge => (g, ge)))

/-- The capabilities in the queues of abandoned channels. -/
def FState.droppedOf (S : FState) (R : List Name) : List Name :=
  (S.M.map Prod.fst).flatMap (fun c =>
    if S.abandonedF R c then match S.M.lookup c with | some mb => mb.q.flatMap Msg.caps | none => [] else [])

/-- No two entries of different groups with one capability. -/
def apartCaps : List (GName × GEntry) → Bool
  | [] => true
  | p :: l => l.all (fun q => decide (p.2.cap = q.2.cap → p.1 = q.1)) && apartCaps l

/-- **Settling, computed.** -/
def FState.settleF (S : FState) : Option FState :=
  match S.reachF, S.membersF with
  | some R, some ms =>
    let es := S.emptyOf ms
    if apartCaps es then
      some {
        Φ := es.map (fun p => (p.2.cap, FutVal.val (outcomeOf p.2.mark))) ++
          ((S.droppedOf R).map (fun φ => (φ, FutVal.err .dropped)) ++ S.Φ)
        M := S.M.map (fun p => (p.1, if S.abandonedF R p.1 then { p.2 with q := [] } else p.2))
        T := S.T
        G := S.G.filter (fun p => decide (p.1 ∈ ms))
        grp := S.grp }
    else none
  | _, _ => none

theorem lookup_map_key {α β : Type} (f : Nat → α → β) : ∀ (l : List (Nat × α)) (n : Nat),
    (l.map (fun p => (p.1, f p.1 p.2))).lookup n = (l.lookup n).map (f n)
  | [], _ => rfl
  | (m, a) :: l, n => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : n = m
    · subst e; simp
    · have : (n == m) = false := by simpa using e
      simp only [this]
      exact lookup_map_key f l n

theorem lookup_filter_key {α : Type} (p : Nat → Bool) : ∀ (l : List (Nat × α)) (n : Nat),
    (l.filter (fun q => p q.1)).lookup n = if p n then l.lookup n else none
  | [], n => by simp
  | (m, a) :: l, n => by
    have ih := lookup_filter_key p l n
    by_cases e : n = m
    · subst e
      by_cases hp : p n
      · simp [hp]
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false] at ih ⊢
        exact ih
    · have hne : (n == m) = false := by simpa using e
      by_cases hp : p m
      · simp only [List.filter_cons, hp, ite_true, List.lookup_cons, hne]; exact ih
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, List.lookup_cons, hne]; exact ih

theorem lookup_append {α : Type} (l l' : List (Nat × α)) (n : Nat) :
    (l ++ l').lookup n = (l.lookup n).or (l'.lookup n) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨m, a⟩ := p
    simp only [List.cons_append, List.lookup_cons]
    by_cases e : n = m
    · subst e; simp
    · have : (n == m) = false := by simpa using e
      simp only [this]; exact ih

theorem lookup_const {α : Type} (a : α) : ∀ (l : List Nat) (n : Nat),
    (l.map (fun k => (k, a))).lookup n = if n ∈ l then some a else none
  | [], n => by simp
  | m :: l, n => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : n = m
    · subst e; simp
    · have : (n == m) = false := by simpa using e
      simp only [this, lookup_const a l n, List.mem_cons, e, false_or]

theorem mem_emptyOf {S : FState} {ms : List GName} {g : GName} {ge : GEntry} :
    (g, ge) ∈ S.emptyOf ms ↔ g ∉ ms ∧ S.den.G g = some ge := by
  unfold FState.emptyOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨g', _, h⟩
    split at h
    · cases h
    · rename_i hn
      cases hl : S.G.lookup g' with
      | none => rw [hl] at h; cases h
      | some ge' => rw [hl] at h; cases h; exact ⟨hn, hl⟩
  · rintro ⟨hn, hl⟩
    have hl' : S.G.lookup g = some ge := hl
    exact ⟨g, key_of_lookup hl', by rw [ite_eq_right hn, hl']; rfl⟩

theorem mem_droppedOf {S : FState} {R : List Name} (h : S.reachF = some R) {φ : Name} :
    φ ∈ S.droppedOf R ↔ ∃ c mb m, S.den.M c = some mb ∧ Abandoned S.den c ∧ m ∈ mb.q ∧ φ ∈ m.caps := by
  unfold FState.droppedOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, _, hc⟩
    split at hc
    · rename_i ha
      split at hc
      · rename_i mb hmb
        obtain ⟨m, hm, hφ⟩ := List.mem_flatMap.mp hc
        exact ⟨c, mb, m, hmb, (FState.abandonedF_iff h c).mp ha, hm, hφ⟩
      · cases hc
    · cases hc
  · rintro ⟨c, mb, m, hmb, ha, hm, hφ⟩
    have hmb' : S.M.lookup c = some mb := hmb
    refine ⟨c, key_of_lookup hmb', ?_⟩
    rw [ite_eq_left ((FState.abandonedF_iff h c).mpr ha), hmb']
    exact List.mem_flatMap.mpr ⟨m, hm, hφ⟩

theorem apartCaps_spec : ∀ {l : List (GName × GEntry)}, apartCaps l = true →
    ∀ p q, p ∈ l → q ∈ l → p.2.cap = q.2.cap → p.1 = q.1
  | [], _ => fun _ _ h => by cases h
  | x :: l, h => by
    simp only [apartCaps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro p q hp hq e
    rcases List.mem_cons.mp hp with hp₁ | hp₁ <;> rcases List.mem_cons.mp hq with hq₁ | hq₁
    · rw [hp₁, hq₁]
    · rw [hp₁] at e ⊢; exact h.1 q hq₁ e
    · rw [hq₁] at e ⊢; exact (h.1 p hp₁ e.symm).symm
    · exact apartCaps_spec h.2 p q hp₁ hq₁ e

/-- The first entry of a list of outcomes is that of a group of the list. -/
theorem lookup_outcomes : ∀ (l : List (GName × GEntry)) (φ : Name),
    (∃ p, p ∈ l ∧ p.2.cap = φ ∧
      (l.map (fun p => (p.2.cap, FutVal.val (outcomeOf p.2.mark)))).lookup φ =
        some (.val (outcomeOf p.2.mark))) ∨
    ((∀ p, p ∈ l → p.2.cap ≠ φ) ∧
      (l.map (fun p => (p.2.cap, FutVal.val (outcomeOf p.2.mark)))).lookup φ = none)
  | [], _ => .inr ⟨fun _ h => (by cases h), rfl⟩
  | x :: l, φ => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : φ = x.2.cap
    · exact .inl ⟨x, List.mem_cons_self, e.symm, by simp [e]⟩
    · have : (φ == x.2.cap) = false := by simpa using e
      simp only [this]
      rcases lookup_outcomes l φ with ⟨p, hp, h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨p, List.mem_cons_of_mem _ hp, h₁, h₂⟩
      · refine .inr ⟨fun p hp => ?_, h₂⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact fun h => e h.symm
        · exact h₁ p hp

/-- What settling does to the future of a group that has ended. -/
theorem settle_group {S : State13} {φ : Name}
    (h : ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g) :
    ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g ∧
      (settle S).Φ φ = some (.val (outcomeOf ge.mark)) :=
  have h₁ := Classical.choose_spec (Classical.choose_spec h)
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h), h₁.1, h₁.2.1, h₁.2.2, by
    unfold settle
    exact dite_eq_left h⟩

/-- To a capability in the queue of an abandoned channel. -/
theorem settle_dropped {S : State13} {φ : Name}
    (h : ¬ ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g)
    (h' : ∃ c mb m, S.M c = some mb ∧ Abandoned S c ∧ m ∈ mb.q ∧ φ ∈ m.caps) :
    (settle S).Φ φ = some (.err .dropped) := by
  unfold settle
  exact (dite_eq_right h).trans (ite_eq_left h')

/-- And to every other future: nothing. -/
theorem settle_same {S : State13} {φ : Name}
    (h : ¬ ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g)
    (h' : ¬ ∃ c mb m, S.M c = some mb ∧ Abandoned S c ∧ m ∈ mb.q ∧ φ ∈ m.caps) :
    (settle S).Φ φ = S.Φ φ := by
  unfold settle
  exact (dite_eq_right h).trans (ite_eq_right h')

theorem State13.eq_of {S S' : State13} (h₁ : S.Φ = S'.Φ) (h₂ : S.M = S'.M) (h₃ : S.T = S'.T)
    (h₄ : S.G = S'.G) (h₅ : S.grp = S'.grp) : S = S' := by
  cases S; cases S'
  simp only at h₁ h₂ h₃ h₄ h₅
  subst h₁; subst h₂; subst h₃; subst h₄; subst h₅
  rfl

open Classical in
/-- **The computed settling is the settling of §3.1.** -/
theorem FState.settleF_den {S S' : FState} (h : S.settleF = some S') : S'.den = settle S.den := by
  unfold FState.settleF at h
  split at h
  · rename_i R ms hR hms
    dsimp only at h
    split at h
    · rename_i hcaps
      cases h
      have hmem := FState.membersF_iff hms
      have hab := FState.abandonedF_iff hR
      refine State13.eq_of ?_ ?_ rfl ?_ rfl
      · -- the futures
        funext φ
        show List.lookup φ (_ ++ (_ ++ _)) = _
        rw [lookup_append, lookup_append, lookup_const]
        rcases lookup_outcomes (S.emptyOf ms) φ with ⟨p, hp, hc, hl⟩ | ⟨hno, hl⟩
        · rw [hl]
          obtain ⟨g, ge⟩ := p
          obtain ⟨hg, hge⟩ := mem_emptyOf.mp hp
          obtain ⟨g', ge', hge', hc', hm', hs⟩ :=
            settle_group ⟨g, ge, hge, hc, fun hm => hg ((hmem g).mpr hm)⟩
          have hp' : (g', ge') ∈ S.emptyOf ms := mem_emptyOf.mpr ⟨fun hm => hm' ((hmem _).mp hm), hge'⟩
          have e : g = g' := apartCaps_spec hcaps _ _ hp hp' (hc.trans hc'.symm)
          subst e
          rw [hge] at hge'
          cases hge'
          rw [hs]
          rfl
        · rw [hl]
          have hnex : ¬ ∃ g ge, S.den.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S.den g := by
            rintro ⟨g, ge, hge, hc, hm⟩
            exact hno (g, ge) (mem_emptyOf.mpr ⟨fun h => hm ((hmem g).mp h), hge⟩) hc
          by_cases hd : φ ∈ S.droppedOf R
          · rw [ite_eq_left hd, settle_dropped hnex ((mem_droppedOf hR).mp hd)]
            rfl
          · rw [ite_eq_right hd, settle_same hnex (fun hx => hd ((mem_droppedOf hR).mpr hx))]
            rfl
      · -- the channels
        funext c
        show List.lookup c (S.M.map _) = (S.den.M c).map _
        rw [lookup_map_key (fun c (mb : MBox) => if S.abandonedF R c then { mb with q := [] } else mb)]
        show (S.den.M c).map _ = _
        congr 1
        funext mb
        by_cases ha : Abandoned S.den c
        · rw [ite_eq_left ((hab c).mpr ha), ite_eq_left ha]
        · rw [ite_eq_right (fun hx => ha ((hab c).mp hx)), ite_eq_right ha]
      · -- the groups
        funext g
        show List.lookup g (S.G.filter _) = if HasMember S.den g then S.den.G g else none
        rw [lookup_filter_key (fun g => decide (g ∈ ms))]
        by_cases hm : HasMember S.den g
        · rw [ite_eq_left (by simpa using (hmem g).mpr hm), ite_eq_left hm]
          rfl
        · rw [ite_eq_right (by simpa using fun hx => hm ((hmem g).mp hx)), ite_eq_right hm]
    · cases h
  · cases h

end StreamLog
