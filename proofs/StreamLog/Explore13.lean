/-
StreamLog v0.13.14, §3: **all traces of a program.**

Whoever explores a program hands over an `Atlas`: how each state came about, and where each step leads, with the maps of names between the
state that the step gives and the one that was there already. `tracesF` computes every state anew (`stepF`) and compares: each task of each
state sleeps, or its step leads to a state of the atlas; a send that could go either way is tried both ways. If all this holds, it says which
traces there are, and these are **exactly the traces that the specification allows** (`traces_exact`).

The environment has a list of values, and a task that listens takes the next one, if it is for its channel. If the values may come at any time
(`early`), the traces are those of the specification of which the inputs are the first values of the list; if they come when the program
waits, those of the line protocol (`fed_exact`).

One direction is that of the checker of runs: each state of the atlas is reached. The other rests on `Twins'.step`, that a task has only one
step up to names, and `Twins'.input`, that the same input leads to the same state: so the steps that the functions find stand for all steps of
the rules.
-/
import StreamLog.Inputs13

namespace StreamLog

/-! ### The functions -/

/-- Where a step leads: the number of the state, and the maps to it. -/
structure Edge where
  to : Nat
  guide : Guide

/-- What is handed over: for each state but the first, the earlier one that it comes from and the choice, or none if the next value is left
out; for each state and task, with and without `gone`, where the step leads; and for each state where the state without the next value is. -/
structure Atlas where
  origins : List (Nat × Option Choice)
  edge : Nat → Ident → Bool → Option Edge
  skip : Nat → Option Edge

def seenLabels (ℓ : Label13) : List Label13 := [ℓ].filter Label13.visible

/-- A place on the way of a run: the state, what the run has shown, and the values that are still to come. -/
structure Spot where
  state : FState
  shown : List Label13
  left : List (Name × Term)

abbrev Charted := Array Spot

/-- Whether a task listens at the channel. -/
def FState.heard (D : Decls) (S : FState) (c : Name) : Bool :=
  (S.T.map Prod.fst).any (fun i => match S.T.lookup i with | some t => decide (S.listens D i t = some c) | none => false)

/-- What is still to come after a step with this label: an input has to be the next value, and may have to wait until the program does. -/
def Spot.leftF (D : Decls) (early : Bool) (N : Spot) : Label13 → Option (List (Name × Term))
  | .inp c v =>
    match N.left with
    | p :: w => if p = (c, v) ∧ (early = true ∨ N.state.endsF D = some .waits) then some w else none
    | [] => none
  | _ => some N.left

/-- What is still to come if the next value is left out, since the program waits and no task listens at its channel. -/
def Spot.skipF (D : Decls) (early : Bool) (N : Spot) : Option (List (Name × Term)) :=
  match N.left with
  | p :: w => if early = false ∧ N.state.endsF D = some .waits ∧ N.state.heard D p.1 = false then some w else none
  | [] => none

def Spot.nextF (P : Program) (σ : Setting) (early : Bool) (N : Spot) : Option Choice → Option Spot
  | some ch =>
    match stepF P σ N.state ch with
    | some (ℓ, U) => (N.leftF P.D early ℓ).map (fun w => ⟨U, N.shown ++ seenLabels ℓ, w⟩)
    | none => none
  | none => (N.skipF P.D early).map (fun w => { N with left := w })

def chartF (P : Program) (σ : Setting) (early : Bool) : List (Nat × Option Choice) → Charted → Option Charted
  | [], l => some l
  | (p, o) :: os, l =>
    match l[p]? with
    | some N =>
      match N.nextF P σ early o with
      | some N' => chartF P σ early os (l.push N')
      | none => none
    | none => none

/-- The state is one of the chart up to names, with the same things shown and the same values to come. -/
def leadsTo (ps : List TParam) (exts : List Name) (l : Charted) (T : List Label13) (w : List (Name × Term)) (U : FState) : Option Edge → Bool
  | some e =>
    match l[e.to]? with
    | some N => decide (N.shown = T) && decide (N.left = w) && U.alike ps exts e.guide N.state
    | none => false
  | none => false

/-- The same of what a step gives. -/
def Spot.leads (D : Decls) (early : Bool) (ps : List TParam) (exts : List Name) (l : Charted) (N : Spot) (e : Option Edge)
    (r : Label13 × FState) : Bool :=
  match N.leftF D early r.1 with
  | some w => leadsTo ps exts l (N.shown ++ seenLabels r.1) w r.2 e
  | none => false

/-- A negated call or an aggregate that comes next in the search gets no names but those of the environment. -/
def tameB (D : Decls) (t : Task) : Bool :=
  match t.st with
  | .srch ((_, .neg _ ū _) :: _) _ | .srch ((_, .agg _ _ _ _ ū _) :: _) _ => (Term.namesL ū).all (fun n => (D.ext n).isSome)
  | _ => true

/-- The task sleeps; or it listens, and if the next value is for its channel and may come now, the step leads to a state that is there; or its
step does, in both ways if it can go two. -/
def coveredF (P : Program) (σ : Setting) (early : Bool) (ps : List TParam) (exts : List Name) (l : Charted) (edge : Bool → Option Edge)
    (N : Spot) (R : List Name) (i : Ident) (t : Task) : Bool :=
  tameB P.D t &&
  (N.state.asleep R i t ||
    match N.state.listens P.D i t with
    | some c =>
      (match N.left with
      | p :: _ =>
        if p.1 = c ∧ (early = true ∨ N.state.endsF P.D = some .waits) then
          (match stepF P σ N.state { task := i, input := some p.2 } with
          | some r => N.leads P.D early ps exts l (edge false) r
          | none => false)
        else true
      | [] => true)
    | none =>
      (match stepF P σ N.state { task := i } with
        | some r => N.leads P.D early ps exts l (edge false) r
        | none => false) &&
      (match stepF P σ N.state { task := i, gone := true } with
        | some r => N.leads P.D early ps exts l (edge true) r
        | none => (raisesF σ.rank N.state R t).isNone))

def stateOk (P : Program) (σ : Setting) (early : Bool) (ps : List TParam) (exts : List Name) (l : Charted)
    (edge : Ident → Bool → Option Edge) (skip : Option Edge) (N : Spot) : Bool :=
  (match N.state.reachF with
  | some R => (N.state.T.map Prod.fst).all (fun i =>
      match N.state.T.lookup i with
      | some t => coveredF P σ early ps exts l (edge i) N R i t
      | none => true)
  | none => false) &&
  (match N.skipF P.D early with
  | some w => leadsTo ps exts l N.shown w N.state skip
  | none => true)

/-- How a run ends here: one that waits has been given every value, unless they may come early. -/
def Spot.endF (D : Decls) (early : Bool) (N : Spot) : Option End :=
  match N.state.endsF D with
  | some .waits => if early = true ∨ N.left = [] then some .waits else none
  | o => o

/-- **The traces of the program from `P₀`**, with the values `w` from the environment, if the atlas is complete. -/
def tracesF (P : Program) (σ : Setting) (early : Bool) (P₀ : Proc) (w : List (Name × Term)) (ps : List TParam) (exts : List Name) (A : Atlas) :
    Option (List (List Label13 × End)) :=
  if w.all (fun p => σ.okIn p.1 p.2) then
    match chartF P σ early A.origins #[⟨FState.initial P₀, [], w⟩] with
    | some l =>
      if (List.range l.size).all (fun k => match l[k]? with | some N => stateOk P σ early ps exts l (A.edge k) (A.skip k) N | none => true) then
        some (l.toList.filterMap (fun N => (N.endF P.D early).map (fun e => (N.shown, e))))
      else none
    | none => none
  else none

/-! ### Small facts about the rules -/

theorem Twins'.symm {P : Program} {Δ Δ' : NCtx} {S S' : State13} {Pis Pis' : Ident → PCtx} {d : Maps} (H : Twins' P Δ Δ' S S' Pis Pis' d) :
    Twins' P Δ' Δ S' S Pis' Pis d.inv :=
  { ok := H.ok, left := H.right, right := H.left, iso := H.iso.symm, external := H.external, endsL := H.endsR, endsR := H.endsL }

section Rules

variable {P : Program} {S S' : State13}

/-- What raises an error is no end, no `|`, no `spawn` and no `group`. -/
theorem Raises13.form {t : Task} {e : Err} (h : Raises13 P S t e) : t.proc ≠ .nil ∧ (∀ Q₁ Q₂, t.proc ≠ .par Q₁ Q₂) ∧
    (∀ q es Q, t.proc ≠ .act (.spawn q es) Q) ∧ ∀ w q es Q, t.proc ≠ .act (.group w q es) Q := by
  have view : ∀ {Q₀ : Proc}, ((∃ a, Q₀.sendView = some a) ∨ ∃ a, Q₀.recvView = some a) → Q₀ ≠ .nil ∧ (∀ Q₁ Q₂, Q₀ ≠ .par Q₁ Q₂) ∧
      (∀ q es Q, Q₀ ≠ .act (.spawn q es) Q) ∧ ∀ w q es Q, Q₀ ≠ .act (.group w q es) Q := by
    intro Q₀ h
    refine ⟨?_, fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;> intro e <;> subst e <;>
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  cases h with
  | sendGone hv => exact view (.inl ⟨_, hv⟩)
  | recvEnd hv | recvEndErr hv => exact view (.inr ⟨_, hv⟩)
  | _ => exact ⟨fun e => by (cases e), fun _ _ e => by (cases e), fun _ _ _ e => by (cases e), fun _ _ _ _ e => by (cases e)⟩

/-- A step with the label of an error is one of a task that raises it. -/
theorem TStep13.raised {ℓ : Label13} {i : Ident} {U : State13} (h : TStep13 P S ℓ i U) (he : ℓ.isErr = true) {t : Task} (hi : S.T i = some t) :
    ¬ Doomed S i ∧ ∃ e, Raises13 P S t e := by
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» _ _ hl => cases hl <;> cases he
  | error ht hd hr _ => rw [hi] at ht; cases ht; exact ⟨hd, _, hr⟩
  | caught ht hd hr _ => rw [hi] at ht; cases ht; exact ⟨hd, _, hr⟩
  | _ => cases he

/-- A step without it, of a task that raises an error in the other state, is one by a rule of this task alone. -/
theorem TStep13.goes {ℓ : Label13} {i : Ident} {U : State13} (h : TStep13 P S ℓ i U) (he : ℓ.isErr = false) {t t' : Task}
    (hi : S.T i = some t) (hd : ¬ Doomed S i) {ν : Ren} (hs : t.Same ν t') {e : Err} (hr : Raises13 P S' t' e) :
    ∃ o Φ M t₂, LStep13 P S o t ℓ Φ M t₂ := by
  obtain ⟨ρ, β, _, hp, hst⟩ := hs
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» ht _ hl => rw [hi] at ht; cases ht; exact ⟨_, _, _, _, hl⟩
  | error | caught => cases he
  | wakeDoomed _ _ hd' | kill _ _ hd' => exact (hd hd').elim
  | done ht _ => rw [hi] at ht; cases ht; exact (hr.form.1 hp).elim
  | par ht _ _ _ _ => rw [hi] at ht; cases ht; exact (hr.form.2.1 _ _ hp).elim
  | spawn ht _ _ => rw [hi] at ht; cases ht; exact (hr.form.2.2.1 _ _ _ hp).elim
  | group ht _ _ _ => rw [hi] at ht; cases ht; exact (hr.form.2.2.2 _ _ _ _ hp).elim

theorem tameB_sound {D : Decls} {t : Task} (h : tameB D t = true) : t.Tame D := by
  intro Ξ A e b hb
  obtain ⟨r, G⟩ := b
  cases Ξ with
  | nil => cases hb
  | cons c R =>
    cases hb
    unfold tameB at h
    rw [e] at h
    cases G with
    | neg _ ū _ => exact fun n hn => Option.isSome_iff_ne_none.mp (List.all_eq_true.mp h n hn)
    | agg _ _ _ _ ū _ => exact fun n hn => Option.isSome_iff_ne_none.mp (List.all_eq_true.mp h n hn)
    | _ => trivial

theorem Goal.Tame.of_ren {D : Decls} {π ν : Ren} {G : Goal} (hext : ∀ n, D.ext (ν.f n) ≠ none → D.ext n ≠ none) (h : (G.ren π ν).Tame D) :
    G.Tame D := by
  have key : ∀ ū : List Term, (∀ n, n ∈ Term.namesL (ū.map (Term.ren π ν)) → D.ext n ≠ none) → ∀ n, n ∈ Term.namesL ū → D.ext n ≠ none :=
    fun ū h n hn => hext n (h _ (by rw [Term.namesL_map_ren]; exact List.mem_map_of_mem hn))
  cases G with
  | neg _ ū _ => exact key ū h
  | agg _ _ _ _ ū _ => exact key ū h
  | _ => trivial

/-- Whether the next goal of a search is tame does not depend on names. -/
theorem Iso.tame {d : Maps} (h : Iso P.D d S S') {t t' : Task} (hs : t.Same d.ν t') (ht : t'.Tame P.D) : t.Tame P.D := by
  intro Ξ A e b hb
  obtain ⟨Q, s⟩ := t
  obtain ⟨Q', s'⟩ := t'
  obtain ⟨ρ, β, _, _, hst⟩ := hs
  have e : s = .srch Ξ A := e
  subst e
  cases s' with
  | run | waitf _ | waitc _ | blk _ => exact hst.elim
  | srch Ξ' A' =>
    obtain ⟨hΞ, _⟩ := hst
    cases Ξ with
    | nil => cases hb
    | cons c R =>
      cases hb
      cases Ξ' with
      | nil => exact hΞ.elim
      | cons c' R' =>
        obtain ⟨⟨π, e⟩, _⟩ := hΞ
        have := ht _ _ rfl c' rfl
        rw [e] at this
        refine Goal.Tame.of_ren (π := π) (ν := d.ν) (fun n hn => ?_) this
        have hx := h.symm.ext _ hn
        rw [d.inv_ν] at hx
        rw [← hx] at hn; exact hn

/-- A task that is doomed gives no error. -/
theorem TStep13.doomed {ℓ : Label13} {i : Ident} {U : State13} (h : TStep13 P S ℓ i U) (hd : Doomed S i) : ℓ.isErr = false := by
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» _ hn | done _ hn | par _ hn | spawn _ hn | group _ hn | error _ hn | caught _ hn => exact (hn hd).elim
  | wakeDoomed | kill => rfl

end Rules

/-! ### What the computed step says of itself -/

section Computed

variable {P : Program} {σ : Setting} {F : FState} {R : List Name}

theorem errorF_isErr {i : Ident} {t : Task} {e : Err} {r : Label13 × FState} (h : errorF F i t e = some r) : r.1.isErr = true := by
  unfold errorF at h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem stepF_rule {ch : Choice} {ℓ : Label13} {U : FState} (h : stepF P σ F ch = some (ℓ, U)) : ∃ U₁, ruleF P σ F ch = some (ℓ, U₁) := by
  unfold stepF at h
  split at h
  · rename_i ℓ₁ S₁ hr
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨_, hr⟩
  · cases h

/-- With `gone`, a task whose group has no mark raises an error or does nothing. -/
theorem stepF_gone (hR : F.reachF = some R) {i : Ident} {t : Task} (hi : F.T.lookup i = some t) (hd : ¬ Doomed F.den i) {ℓ : Label13} {U : FState}
    (h : stepF P σ F { task := i, gone := true } = some (ℓ, U)) : ℓ.isErr = true := by
  obtain ⟨U₁, h⟩ := stepF_rule h
  have hd' : F.doomedF i = false := by
    cases e : F.doomedF i with
    | false => rfl
    | true => exact (hd ((F.doomedF_iff i).mp e)).elim
  simp only [ruleF, ruleAt, hi, hR, hd', ite_true, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact errorF_isErr h

/-- Without it, a send that can go on does. -/
theorem stepF_send (hR : F.reachF = some R) {i : Ident} {Q₀ Q : Proc} {k u : Term} {ws : List Cap} (hv : Q₀.sendView = some (k, u, ws, Q))
    (hi : F.T.lookup i = some ⟨Q₀, .run⟩) (hd : ¬ Doomed F.den i) (hs : sendF P F R Q₀ k u ws Q ≠ none) {ℓ : Label13} {U : FState}
    (h : stepF P σ F { task := i } = some (ℓ, U)) : ℓ.isErr = false := by
  obtain ⟨U₁, h⟩ := stepF_rule h
  have hd' : F.doomedF i = false := by
    cases e : F.doomedF i with
    | false => rfl
    | true => exact (hd ((F.doomedF_iff i).mp e)).elim
  obtain ⟨⟨ℓ₁, Φ₁, M₁, t₁⟩, ho⟩ := Option.ne_none_iff_exists'.mp hs
  have hl : ℓ₁.isErr = false := by
    unfold sendF at ho
    split at ho
    · split at ho
      · split at ho
        · split at ho
          · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp ho; cases e; rfl
          · cases ho
        · split at ho
          · cases ho; rfl
          · cases ho
      · split at ho
        · cases ho; rfl
        · cases ho
    · cases ho
  unfold Proc.sendView at hv
  split at hv <;> cases hv <;>
  · simp only [ruleF, ruleAt, hi, hR, hd', Bool.false_eq_true, ite_false, localF, runF, ho] at h
    split at h
    · cases h
    · cases h; exact hl

end Computed

/-! ### What is reached -/

theorem FState.heard_iff {D : Decls} {F : FState} {c : Name} : F.heard D c = true ↔ ∃ i t, F.den.T i = some t ∧ Listens D F.den i t c := by
  unfold FState.heard
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, h⟩
    cases hi : F.T.lookup i with
    | none => rw [hi] at h; cases h
    | some t => rw [hi] at h; exact ⟨i, t, hi, listensF_iff.mp (of_decide_eq_true h)⟩
  · rintro ⟨i, t, hi, hl⟩
    have hi : F.T.lookup i = some t := hi
    exact ⟨i, key_of_lookup hi, by rw [hi]; exact decide_eq_true (listensF_iff.mpr hl)⟩

section Exact

variable {P : Program} {cls : Sym → List (List Var × Goal)} {lev : Sym → Nat} {early : Bool} {P₀ : Proc} {w₀ : List (Name × Term)}
  {ps : List TParam}

/-- What is known of a state that the program reaches, with the values `w` still to come. -/
structure Reached (P : Program) (cls : Sym → List (List Var × Goal)) (lev : Sym → Nat) (early : Bool) (P₀ : Proc) (w₀ : List (Name × Term))
    (ps : List TParam) (S : State13) (T : List Label13) (w : List (Name × Term)) : Prop where
  steps : ∃ ls, Fed (P.spec cls lev) early (State13.initial P₀ 0) w₀ ls S w ∧ ls.filter Label13.visible = T
  typed : ∃ Δ, WTS13 (P.spec cls lev) Δ S
  ends : S.EndsApart
  inst : S.InstOn ps
  /-- what comes is a value of its channel -/
  given : ∀ p, p ∈ w → ∃ τ, P.D.ext p.1 = some (.ch τ) ∧ HasTy P.D NCtx.empty Ctx.empty p.2 τ

/-- The same of a place in the chart. -/
abbrev Spot.Reached (P : Program) (cls : Sym → List (List Var × Goal)) (lev : Sym → Nat) (early : Bool) (P₀ : Proc) (w₀ : List (Name × Term))
    (ps : List TParam) (N : Spot) : Prop := StreamLog.Reached P cls lev early P₀ w₀ ps N.state.den N.shown N.left

theorem fixed_spec (hP : P.Standing13 cls lev) : (P.spec cls lev).Fixed cls :=
  ⟨hP.preds, hP.procs, hP.interp, fun τ => ⟨(hP.order τ).irrefl, (hP.order τ).trans, (hP.order τ).total⟩⟩

section

variable {S S' U : State13} {T T' : List Label13} {w w' : List (Name × Term)}

theorem Reached.next (hP : P.Standing13 cls lev) (hI : P.InstOn cls ps) {ℓ : Label13} {i : Ident}
    (h : Reached P cls lev early P₀ w₀ ps S T w) (hs : TStep13 (P.spec cls lev) S ℓ i U) (hw : ∀ p, p ∈ w' → p ∈ w)
    (hf : ∀ ls, Fed (P.spec cls lev) early (State13.initial P₀ 0) w₀ ls S w →
      Fed (P.spec cls lev) early (State13.initial P₀ 0) w₀ (ls ++ [ℓ]) U w') : Reached P cls lev early P₀ w₀ ps U (T ++ seenLabels ℓ) w' := by
  obtain ⟨ls, hls, rfl⟩ := h.steps
  obtain ⟨Δ, ht⟩ := h.typed
  obtain ⟨Δ', _, ht'⟩ := theorem1_v13 hP.toCore13 ht hs
  exact ⟨⟨_, hf ls hls, List.filter_append ..⟩, ⟨Δ', ht'⟩, tstep_ends hs h.ends,
    step13_instOn (P := P.spec cls lev) (fixed_spec hP) ⟨hI.pred, hI.proc⟩ hs h.inst, fun p hp => h.given p (hw p hp)⟩

/-- After a step of the program by itself. -/
theorem Reached.own (hP : P.Standing13 cls lev) (hI : P.InstOn cls ps) {ℓ : Label13} {i : Ident} (h : Reached P cls lev early P₀ w₀ ps S T w)
    (hs : TStep13 (P.spec cls lev) S ℓ i U) (hn : ∀ c v, ℓ ≠ .inp c v) : Reached P cls lev early P₀ w₀ ps U (T ++ seenLabels ℓ) w :=
  h.next hP hI hs (fun _ hp => hp) (fun _ hf => hf.append (.own (.task hs) hn .nil))

/-- After an input. -/
theorem Reached.give (hP : P.Standing13 cls lev) (hI : P.InstOn cls ps) {c : Name} {v : Term} {i : Ident}
    (h : Reached P cls lev early P₀ w₀ ps S T ((c, v) :: w)) (hq : early = true ∨ AtEnd (P.spec cls lev) S .waits)
    (hs : TStep13 (P.spec cls lev) S (.inp c v) i U) : Reached P cls lev early P₀ w₀ ps U (T ++ seenLabels (.inp c v)) w :=
  h.next hP hI hs (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hf => hf.append (.give hq (.task hs) .nil))

/-- Without the next value. -/
theorem Reached.skip {c : Name} {v : Term} (h : Reached P cls lev early P₀ w₀ ps S T ((c, v) :: w)) (he : early = false)
    (hq : AtEnd (P.spec cls lev) S .waits) (hn : ¬ ∃ U, Step13 (P.spec cls lev) S (.inp c v) (some U)) :
    Reached P cls lev early P₀ w₀ ps S T w := by
  obtain ⟨ls, hls, rfl⟩ := h.steps
  refine ⟨⟨ls, ?_, rfl⟩, h.typed, h.ends, h.inst, fun p hp => h.given p (List.mem_cons_of_mem _ hp)⟩
  have := hls.append (.skip he hq hn .nil)
  rw [List.append_nil] at this; exact this

theorem Reached.twins (hP : P.Standing13 cls lev) {d : Maps} (h : Reached P cls lev early P₀ w₀ ps S T w)
    (h' : Reached P cls lev early P₀ w₀ ps S' T' w') (hi : Iso P.D d S S') : ∃ Δ Δ' Pis Pis', Twins' (P.spec cls lev) Δ Δ' S S' Pis Pis' d := by
  obtain ⟨Δ, ⟨Pis, hw, _⟩, _⟩ := h.typed
  obtain ⟨Δ', ⟨Pis', hw', _⟩, _⟩ := h'.typed
  exact ⟨Δ, Δ', Pis, Pis', ⟨⟨hP.wf.ok.ok, hw.toWTW13U, hw'.toWTW13U, hi, hP.external⟩, h.ends, h'.ends⟩⟩

theorem Reached.inner (hP : P.Standing13 cls lev) (h : Reached P cls lev early P₀ w₀ ps S T w) : S.Inner P.D := by
  obtain ⟨Δ, ⟨Pis, hw, _⟩, _⟩ := h.typed
  exact WTW13U.inner (P := P.spec cls lev) hP.wf.ok.ok hw.toWTW13U

end

/-- A computed step from a state that is reached is one of the rules. -/
theorem Reached.computed (hP : P.Standing13 cls lev) {σ : Setting} (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) {F U : FState} {T : List Label13}
    {w : List (Name × Term)} (h : Reached P cls lev early P₀ w₀ ps F.den T w) {ch : Choice} {ℓ : Label13} (hs : stepF P σ F ch = some (ℓ, U)) :
    TStep13 (P.spec cls lev) F.den ℓ ch.task U.den := by
  obtain ⟨Δ, hw⟩ := h.typed
  rw [← stepF_spec (cls := cls) (ℓ := lev)] at hs
  unfold stepF at hs
  split at hs
  · rename_i ℓ₁ S₁ hr
    obtain ⟨S₂, hset, e⟩ := Option.map_eq_some_iff.mp hs
    cases e
    exact ⟨S₁.den, ruleF_sound hP.wf.ok.ok (hσ Δ) (fun i t ht => taskOk_of_typed hP hw ht) hr, FState.settleF_den hset⟩
  · cases hs

theorem Reached.endsF (hP : P.Standing13 cls lev) {F : FState} {T : List Label13} {w : List (Name × Term)}
    (h : Reached P cls lev early P₀ w₀ ps F.den T w) {e : End} (he : F.endsF P.D = some e) : AtEnd (P.spec cls lev) F.den e := by
  obtain ⟨Δ, ⟨Pis, hw, _⟩, _⟩ := h.typed
  exact FState.endsF_sound hP.wf.ok.ok hP.wf.extInhabited hw.toWTW13U he

/-- What a computed step leads to is reached, if the label fits. -/
theorem Spot.Reached.leftF (hP : P.Standing13 cls lev) (hI : P.InstOn cls ps) {N : Spot} (h : N.Reached P cls lev early P₀ w₀ ps) {ℓ : Label13}
    {i : Ident} {U : State13} {w : List (Name × Term)} (hs : TStep13 (P.spec cls lev) N.state.den ℓ i U) (hw : N.leftF P.D early ℓ = some w) :
    StreamLog.Reached P cls lev early P₀ w₀ ps U (N.shown ++ seenLabels ℓ) w := by
  by_cases hn : ∃ c v, ℓ = .inp c v
  · obtain ⟨c, v, rfl⟩ := hn
    unfold Spot.leftF at hw
    dsimp only at hw
    split at hw
    · rename_i p w' e
      split at hw
      · rename_i hc
        cases hw
        obtain ⟨rfl, hq⟩ := hc
        have h : StreamLog.Reached P cls lev early P₀ w₀ ps N.state.den N.shown ((c, v) :: w) := e ▸ h
        exact h.give hP hI (hq.imp id (h.endsF hP)) hs
      · cases hw
    · cases hw
  · have hn : ∀ c v, ℓ ≠ .inp c v := fun c v e => hn ⟨c, v, e⟩
    have e : N.leftF P.D early ℓ = some N.left := by
      cases ℓ <;> first | rfl | exact (hn _ _ rfl).elim
    rw [e] at hw; cases hw
    exact StreamLog.Reached.own hP hI h hs hn

/-- **Every place of the chart is reached.** -/
theorem chartF_reached (hP : P.Standing13 cls lev) {σ : Setting} (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps) :
    ∀ (os : List (Nat × Option Choice)) (l l' : Charted), (∀ (k : Nat) (N : Spot), l[k]? = some N → N.Reached P cls lev early P₀ w₀ ps) →
      chartF P σ early os l = some l' →
      (∀ (k : Nat) (N : Spot), l'[k]? = some N → N.Reached P cls lev early P₀ w₀ ps) ∧ ∀ N, l[0]? = some N → l'[0]? = some N
  | [], l, l', h, e => by cases e; exact ⟨h, fun _ h => h⟩
  | (p, o) :: os, l, l', h, e => by
    unfold chartF at e
    split at e
    · rename_i N hp
      split at e
      · rename_i N' hs
        have hN := h p _ hp
        have hN' : N'.Reached P cls lev early P₀ w₀ ps := by
          cases o with
          | some ch =>
            unfold Spot.nextF at hs
            dsimp only at hs
            split at hs
            · rename_i ℓ U hst
              obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp hs
              cases e
              exact hN.leftF hP hI (StreamLog.Reached.computed hP hσ hN hst) hw
            · cases hs
          | none =>
            obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp (show (N.skipF P.D early).map _ = some N' from hs)
            cases e
            unfold Spot.skipF at hw
            split at hw
            · rename_i q w' e
              split at hw
              · rename_i hc
                cases hw
                obtain ⟨he, hq, hh⟩ := hc
                obtain ⟨c, v⟩ := q
                have hN : StreamLog.Reached P cls lev early P₀ w₀ ps N.state.den N.shown ((c, v) :: w) := e ▸ hN
                refine hN.skip he (hN.endsF hP hq) ?_
                rintro ⟨U, h⟩
                cases h with
                | task h =>
                  obtain ⟨⟨t, ht, hl⟩, _⟩ := h.listens
                  have : N.state.heard P.D c = true := FState.heard_iff.mpr ⟨_, t, ht, hl⟩
                  rw [this] at hh; cases hh
              · cases hw
            · cases hw
        obtain ⟨h₁, h₂⟩ := chartF_reached hP hσ hI os _ l' (by
          intro k q hk
          rw [Array.getElem?_push] at hk
          split at hk
          · cases hk; exact hN'
          · exact h k q hk) e
        refine ⟨h₁, fun q hq => h₂ q ?_⟩
        rw [Array.getElem?_push]
        split
        · rename_i h0
          have : l[0]? = none := Array.getElem?_eq_none (by omega)
          rw [this] at hq; cases hq
        · exact hq
      · cases e
    · cases e

/-! ### No step leads out of the chart -/

variable {σ : Setting} {exts : List Name} {l : Charted}

/-- The state is, up to names, one of the chart, with the same things shown and the same values to come. -/
def Charted.Has (D : Decls) (l : Charted) (S : State13) (T : List Label13) (w : List (Name × Term)) : Prop :=
  ∃ (k : Nat) (F : FState) (d : Maps), l[k]? = some ⟨F, T, w⟩ ∧ Iso D d S F.den

theorem leadsTo_sound (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) {T : List Label13} {w : List (Name × Term)} {U : FState} {e : Option Edge}
    (h : leadsTo ps exts l T w U e = true) (hl : ∀ (k : Nat) (N : Spot), l[k]? = some N → N.Reached P cls lev early P₀ w₀ ps)
    (hr : U.den.InstOn ps) : l.Has P.D U.den T w := by
  unfold leadsTo at h
  split at h
  · rename_i e
    split at h
    · rename_i N hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, ha⟩ := h
      exact ⟨_, N.state, _, hk, FState.alike_sound hext ha hr (hl _ _ hk).inst⟩
    · cases h
  · cases h

/-- What a computed step gives is in the chart. -/
theorem Spot.leads_sound (hP : P.Standing13 cls lev) (hI : P.InstOn cls ps) (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts)
    (hl : ∀ (k : Nat) (N : Spot), l[k]? = some N → N.Reached P cls lev early P₀ w₀ ps) {N : Spot} (hN : N.Reached P cls lev early P₀ w₀ ps)
    {ℓ : Label13} {U : FState} {i : Ident} {e : Option Edge} (hs : TStep13 (P.spec cls lev) N.state.den ℓ i U.den)
    (h : N.leads P.D early ps exts l e (ℓ, U) = true) :
    ∃ w, N.leftF P.D early ℓ = some w ∧ l.Has P.D U.den (N.shown ++ seenLabels ℓ) w := by
  unfold Spot.leads at h
  split at h
  · rename_i w hw
    exact ⟨w, hw, leadsTo_sound hext h hl (hN.leftF hP hI hs hw).inst⟩
  · cases h

section Covered

variable {S U : State13} {T' : List Label13} {w' : List (Name × Term)} {N : Spot} {d : Maps} {edge : Ident → Bool → Option Edge} {skip : Option Edge}

/-- What `stateOk` says of each task. -/
theorem stateOk_task (hok : stateOk P σ early ps exts l edge skip N = true) :
    ∃ R, N.state.reachF = some R ∧ ∀ j u, N.state.T.lookup j = some u → coveredF P σ early ps exts l (edge j) N R j u = true := by
  unfold stateOk at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hok, _⟩ := hok
  split at hok
  case h_2 => cases hok
  rename_i R hR
  refine ⟨R, hR, fun j u hj => ?_⟩
  have := List.all_eq_true.mp hok j (key_of_lookup hj)
  rw [hj] at this; exact this

/-- **A step of the program by itself, from a state that is the same up to names as one of the chart, leads to one that is, too.** -/
theorem step_covered (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps)
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) (hl : ∀ (k : Nat) (N : Spot), l[k]? = some N → N.Reached P cls lev early P₀ w₀ ps)
    (hS : Reached P cls lev early P₀ w₀ ps S T' w') (hF : N.Reached P cls lev early P₀ w₀ ps) (hiso : Iso P.D d S N.state.den)
    (hok : stateOk P σ early ps exts l edge skip N = true) {ℓ : Label13} {i : Ident} (hs : TStep13 (P.spec cls lev) S ℓ i U)
    (hin : ∀ c v, ℓ ≠ .inp c v) : l.Has P.D U (N.shown ++ seenLabels ℓ) N.left := by
  obtain ⟨F, T, w⟩ := N
  have hF : Reached P cls lev early P₀ w₀ ps F.den T w := hF
  have hiso : Iso P.D d S F.den := hiso
  obtain ⟨t, hi⟩ := hs.actor
  obtain ⟨t', hi', hsame⟩ := hiso.T_some hi
  obtain ⟨Δ, Δ', Pis, Pis', H⟩ := hS.twins hP hF hiso
  have hi'' : F.T.lookup (d.π.f i) = some t' := hi'
  obtain ⟨R, hR, task⟩ := stateOk_task hok
  have hR : F.reachF = some R := hR
  have tame : ∀ j u, S.T j = some u → u.Tame P.D := by
    intro j u hj
    obtain ⟨u', hj', hu⟩ := hiso.T_some hj
    have := task _ u' hj'
    unfold coveredF at this
    rw [Bool.and_eq_true] at this
    exact hiso.tame hu (tameB_sound this.1)
  -- the task does not listen, here and there
  have hnl : ∀ c, ¬ Listens P.D F.den (d.π.f i) t' c := by
    intro c hc
    obtain ⟨v, e⟩ := ((hiso.listens_iff hi hi').mp hc).only (P := P.spec cls lev) (StreamLog.Reached.inner (P := P) hP hS) hi hs
    exact hin c v e
  have hcov := task _ _ hi''
  unfold coveredF at hcov
  rw [Bool.and_eq_true, Bool.or_eq_true] at hcov
  rcases hcov.2 with ha | ha
  · -- the task sleeps, so it has no step
    exfalso
    have hsl := asleepF_sound hR ha
    have := hiso.symm.asleep hi' (t' := t) (by rw [show d.inv.π.f (d.π.f i) = i from d.π.gf i]; exact hi) hsl
    rw [show d.inv.π.f (d.π.f i) = i from d.π.gf i] at this
    exact this.no_step hi ⟨_, _, hs⟩
  have ha : (match F.listens P.D (d.π.f i) t' with | some c => _ | none => _) = true := ha
  split at ha
  case h_1 c hc => exact (hnl c (listensF_iff.mp hc)).elim
  rw [Bool.and_eq_true] at ha
  obtain ⟨ha, hb⟩ := ha
  have hnin : ∀ {ℓ₂ : Label13} {V : State13}, TStep13 (P.spec cls lev) F.den ℓ₂ (d.π.f i) V → ∀ c v, ℓ₂ ≠ .inp c v := by
    rintro ℓ₂ V h₂ c v rfl
    obtain ⟨⟨u, hu, hc⟩, _⟩ := h₂.listens
    rw [hi'] at hu; cases hu
    exact hnl c hc
  split at ha
  case h_2 => cases ha
  rename_i r hr
  obtain ⟨ℓ₁, U₁⟩ := r
  have hstep := hF.computed hP hσ hr
  -- a computed step with the same kind of label is the one
  have done : ∀ {ℓ₂ : Label13} {U₂ : FState} {e : Option Edge}, TStep13 (P.spec cls lev) F.den ℓ₂ (d.π.f i) U₂.den → ℓ.isErr = ℓ₂.isErr →
      Spot.leads P.D early ps exts l ⟨F, T, w⟩ e (ℓ₂, U₂) = true → l.Has P.D U (T ++ seenLabels ℓ) w := by
    intro ℓ₂ U₂ e h₂ hk hlead
    obtain ⟨w₂, hw, k, F', d', hk', hiso'⟩ := Spot.leads_sound (N := ⟨F, T, w⟩) hP hI hext hl hF h₂ hlead
    obtain ⟨rfl, d'', h''⟩ := H.step (fixed_spec hP) tame hs h₂ hk hin (hnin h₂)
    have e : Spot.leftF P.D early ⟨F, T, w⟩ ℓ₂ = some w := by cases ℓ₂ <;> first | rfl | exact (hin _ _ rfl).elim
    rw [e] at hw; cases hw
    exact ⟨k, F', _, hk', h''.trans hiso'⟩
  by_cases hk : ℓ.isErr = ℓ₁.isErr
  · exact done hstep hk ha
  -- otherwise it is a send that could go either way
  have hnd : ¬ Doomed S i := by
    intro hd
    have h₁ := hs.doomed hd
    have h₂ := hstep.doomed ((hiso.doomed_iff hi).mpr hd)
    exact hk (h₁.trans h₂.symm)
  have hnd' : ¬ Doomed F.den (d.π.f i) := fun hd => hnd ((hiso.doomed_iff hi).mp hd)
  have hin₁ : ∀ c v, ℓ₁ ≠ .inp c v := hnin hstep
  obtain ⟨W, st⟩ := t
  obtain ⟨W', st'⟩ := t'
  cases he : ℓ.isErr with
  | false =>
    -- the rule goes on, and the function says that the send fails
    exfalso
    have he₁ : ℓ₁.isErr = true := by
      cases h : ℓ₁.isErr with
      | true => rfl
      | false => exact (hk (he.trans h.symm)).elim
    obtain ⟨_, e, hraise⟩ := hstep.raised he₁ hi'
    obtain ⟨o, Φ, M, t₂, hloc⟩ := hs.goes he hi hnd hsame hraise
    obtain ⟨hrun, ⟨⟨k, u, ws, Q⟩, hv⟩⟩ := H.only_send (fixed_spec hP) hi hsame hloc hin hraise
    have hrun : st = .run := hrun
    subst hrun
    obtain ⟨ρ, β, hβ, hp, hst⟩ := hsame
    cases st' <;> first | exact hst.elim | skip
    have hp : W' = W.ren ρ β := hp
    subst hp
    have hv' : (W.ren ρ β).sendView = some (k.ren ρ β, u.ren ρ β, ws.map (Cap.ren ρ β), Q.ren ρ β) := by
      rw [Proc.sendView_ren₂, show W.sendView = _ from hv]; rfl
    have hc := H.send_computed hR (ρ := ρ) hβ hv hloc
    rw [stepF_send (P := P) hR hv' hi'' hnd' hc hr] at he₁
    cases he₁
  | true =>
    -- the send fails by the rules, and the function has to be asked for it
    have he₁ : ℓ₁.isErr = false := by
      cases h : ℓ₁.isErr with
      | false => rfl
      | true => exact (hk (he.trans h.symm)).elim
    obtain ⟨_, e, hraise⟩ := hs.raised he hi
    have hsame' : Task.Same d.inv.ν ⟨W', st'⟩ ⟨W, st⟩ := hsame.symm
    obtain ⟨o, Φ, M, t₂, hloc⟩ := hstep.goes he₁ hi' hnd' hsame' hraise
    obtain ⟨hrun, ⟨v', hv'⟩⟩ := H.symm.only_send (fixed_spec hP) hi' hsame' hloc hin₁ hraise
    have hrun : st' = .run := hrun
    subst hrun
    obtain ⟨ρ, β, hβ, hp, hst⟩ := hsame
    cases st <;> first | exact hst.elim | skip
    have hp : W' = W.ren ρ β := hp
    subst hp
    have hv' : (W.ren ρ β).sendView = some v' := hv'
    obtain ⟨⟨k, u, ws, Q⟩, hv, _⟩ := Option.map_eq_some_iff.mp ((Proc.sendView_ren₂ ρ β W).symm.trans hv')
    have hg := H.gone_computed hR (ρ := ρ) hβ hv hraise
    split at hb
    · rename_i r hr₂
      obtain ⟨ℓ₂, U₂⟩ := r
      exact done (hF.computed hP hσ hr₂) (he.trans (stepF_gone hR hi'' hnd' hr₂).symm) hb
    · exfalso
      have : raisesF σ.rank F R ⟨W.ren ρ β, .run⟩ = some .closed := by
        unfold Proc.sendView at hv
        split at hv <;> cases hv <;> exact hg
      rw [this] at hb; cases hb

/-- **The next value leads to a state of the chart**, whichever task takes it. -/
theorem give_covered (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps)
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) (hl : ∀ (k : Nat) (N : Spot), l[k]? = some N → N.Reached P cls lev early P₀ w₀ ps)
    (hS : Reached P cls lev early P₀ w₀ ps S T' w') (hF : N.Reached P cls lev early P₀ w₀ ps) (hiso : Iso P.D d S N.state.den)
    (hok : stateOk P σ early ps exts l edge skip N = true) {c : Name} {v : Term} {w : List (Name × Term)} (hw : N.left = (c, v) :: w)
    (hq : early = true ∨ N.state.endsF P.D = some .waits) {i : Ident} (hs : TStep13 (P.spec cls lev) S (.inp c v) i U) :
    l.Has P.D U (N.shown ++ seenLabels (.inp c v)) w := by
  obtain ⟨⟨t, hi, hli⟩, _⟩ := hs.listens
  obtain ⟨t', hi', _⟩ := hiso.T_some hi
  have hli' := hiso.listens hi hi' hli
  obtain ⟨Δ, Δ', Pis, Pis', H⟩ := hS.twins hP hF hiso
  obtain ⟨R, hR, task⟩ := stateOk_task hok
  have hcov := task _ _ hi'
  unfold coveredF at hcov
  rw [Bool.and_eq_true, Bool.or_eq_true] at hcov
  rcases hcov.2 with ha | ha
  · exact ((asleepF_sound hR ha).no_step (P := P.spec cls lev) hi' (by
      obtain ⟨_, τ, he, ht⟩ := hs.listens
      obtain ⟨V, hV⟩ := hli'.takes (P := P.spec cls lev) hi' he ht
      exact ⟨_, _, hV⟩)).elim
  simp only [listensF_iff.mpr hli', hw, true_and, ite_eq_left hq] at ha
  split at ha
  case h_2 => cases ha
  rename_i r hr
  obtain ⟨ℓ₁, U₁⟩ := r
  have hstep := StreamLog.Reached.computed hP hσ hF hr
  obtain ⟨v', rfl⟩ := hli'.only (P := P.spec cls lev) (StreamLog.Reached.inner (P := P) hP hF) hi' hstep
  obtain ⟨w₂, hw₂, k, F', d', hk', hiso'⟩ := Spot.leads_sound hP hI hext hl hF hstep ha
  unfold Spot.leftF at hw₂
  simp only [hw] at hw₂
  split at hw₂
  case isFalse => cases hw₂
  rename_i hc
  cases hw₂
  cases hc.1
  obtain ⟨d'', h''⟩ := H.input hs hstep
  exact ⟨k, F', _, hk', h''.trans hiso'⟩

/-- **Without the next value the state is one of the chart**, if no task takes it. -/
theorem skip_covered (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts)
    (hl : ∀ (k : Nat) (N : Spot), l[k]? = some N → N.Reached P cls lev early P₀ w₀ ps) (hF : N.Reached P cls lev early P₀ w₀ ps)
    (hiso : Iso P.D d S N.state.den) (hok : stateOk P σ early ps exts l edge skip N = true) {c : Name} {v : Term} {w : List (Name × Term)}
    (hw : N.left = (c, v) :: w) (he : early = false) (hq : N.state.endsF P.D = some .waits)
    (hno : ¬ ∃ U, Step13 (P.spec cls lev) S (.inp c v) (some U)) : l.Has P.D S N.shown w := by
  have hh : N.state.heard P.D c = false := by
    cases h : N.state.heard P.D c with
    | false => rfl
    | true =>
      obtain ⟨j, u, hj, hli⟩ := FState.heard_iff.mp h
      have hb : d.π.f (d.π.g j) = j := d.π.fg j
      cases ht : S.T (d.π.g j) with
      | none => have := hiso.T_none ht; rw [hb, hj] at this; cases this
      | some t =>
        have hli := (hiso.listens_iff (t' := u) ht (by rw [hb]; exact hj)).mp (by rw [hb]; exact hli)
        obtain ⟨τ, he, hty⟩ := hF.given (c, v) (by rw [hw]; exact List.mem_cons_self)
        obtain ⟨U, hU⟩ := hli.takes (P := P.spec cls lev) ht he hty
        exact (hno ⟨U, .task hU⟩).elim
  unfold stateOk at hok
  rw [Bool.and_eq_true] at hok
  have hsk := hok.2
  have e : N.skipF P.D early = some w := by
    unfold Spot.skipF
    simp only [hw, he, hq, hh, and_self, ite_true]
  rw [e] at hsk
  obtain ⟨k, F', d', hk, hi⟩ := leadsTo_sound hext hsk hl hF.inst
  exact ⟨k, F', _, hk, hiso.trans hi⟩

end Covered

/-- The beginning is the same as itself. -/
theorem Iso.initial (D : Decls) (P₀ : Proc) : Iso D ⟨Ren.id, Ren.id, Ren.id⟩ (State13.initial P₀ 0) (State13.initial P₀ 0) where
  ext := fun _ _ => rfl
  Φ := fun _ => rfl
  M := fun _ => rfl
  G := fun _ => rfl
  grp := fun _ _ => rfl
  T := fun i => by
    show Option.Rel _ (setAt (fun _ => none) 0 (some (⟨P₀, .run⟩ : Task)) i) (setAt (fun _ => none) 0 (some (⟨P₀, .run⟩ : Task)) i)
    by_cases h : i = 0
    · subst h; rw [setAt_same]; exact .some ⟨Ren.id, Ren.id, fun _ _ => rfl, (Proc.ren_id P₀).symm, trivial⟩
    · rw [setAt_other _ _ h]; exact .none

theorem State13.Alpha.of_eq (S : State13) : S.Alpha S := by
  refine ⟨fun _ => Ren.id, fun _ _ _ _ _ => rfl, ?_⟩
  have : S.T = fun i => (S.T i).map fun t => (⟨t.proc.ren Ren.id Ren.id, t.st⟩ : Task) := by
    funext i
    cases h : S.T i with
    | none => rfl
    | some t => simp only [Option.map_some, Proc.ren_id]
  show S = { S with T := _ }
  rw [← this]

/-- **Where the run is at its end, or waits, `endsF` says so** of the state of the chart. -/
theorem endsF_complete (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) {S : State13} {T' : List Label13} {w' : List (Name × Term)}
    {N : Spot} {d : Maps} (hS : Reached P cls lev early P₀ w₀ ps S T' w') (hF : N.Reached P cls lev early P₀ w₀ ps)
    (hi : Iso P.D d S N.state.den) {edge : Ident → Bool → Option Edge} {skip : Option Edge}
    (hok : stateOk P σ early ps exts l edge skip N = true) {e : End} (he : AtEnd (P.spec cls lev) S e) : N.state.endsF P.D = some e := by
  obtain ⟨F, T, w⟩ := N
  have hF : Reached P cls lev early P₀ w₀ ps F.den T w := hF
  have hi : Iso P.D d S F.den := hi
  show F.endsF P.D = some e
  have back : ∀ j, S.T (d.π.g j) = none → F.den.T j = none := fun j h => by
    have := hi.T_none h
    rw [d.π.fg j] at this; exact this
  obtain ⟨Δ, hw⟩ := hS.typed
  obtain ⟨R, hR, task⟩ := stateOk_task hok
  have hR : F.reachF = some R := hR
  -- a task without a step sleeps, and the function sees it
  have sleeps : ∀ {j u t}, F.T.lookup j = some u → S.T (d.π.g j) = some t → AsleepAt S (d.π.g j) t.st → F.asleep R j u = true := by
    intro j u t hj ht hsl
    have hj' : F.den.T (d.π.f (d.π.g j)) = some u := by rw [d.π.fg j]; exact hj
    have hsl := hi.asleep ht hj' hsl
    rw [d.π.fg j] at hsl
    have h : coveredF P σ early ps exts l (edge j) ⟨F, T, w⟩ R j u = true := task j u hj
    unfold coveredF at h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · exact h
    · exfalso
      have h : (match F.listens P.D j u with | some c => _ | none => _) = true := h
      split at h
      · rename_i c hc
        have hc := listensF_iff.mp hc
        have := hsl.2
        rw [hc.run] at this; exact this
      · rw [Bool.and_eq_true] at h
        obtain ⟨h, _⟩ := h
        split at h
        case h_2 => cases h
        rename_i r hr
        exact hsl.no_step (P := P.spec cls lev) hj ⟨_, _, hF.computed hP hσ hr⟩
  have nonempty : ∀ {i t}, S.T i = some t → ((F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome)).isEmpty = false := by
    intro i t ht
    obtain ⟨t', ht', _⟩ := hi.T_some ht
    have ht' : F.T.lookup (d.π.f i) = some t' := ht'
    have : d.π.f i ∈ (F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome) := List.mem_filter.mpr ⟨key_of_lookup ht', by rw [ht']; rfl⟩
    cases h : (F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome) with
    | nil => rw [h] at this; cases this
    | cons _ _ => rfl
  have all : ∀ {f : Ident → Task → Bool}, (∀ j u t, F.T.lookup j = some u → S.T (d.π.g j) = some t → f j u = true) →
      ((F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome)).all
        (fun i => match F.T.lookup i with | some t => f i t | none => true) = true := by
    intro f hf
    refine List.all_eq_true.mpr (fun j _ => ?_)
    cases hj : F.T.lookup j with
    | none => rfl
    | some u =>
      cases ht : S.T (d.π.g j) with
      | none => rw [show F.T.lookup j = none from back j ht] at hj; cases hj
      | some t => exact hf j u t hj ht
  cases e with
  | ok =>
    cases (show Step13 _ _ .ok none from he S (State13.Alpha.of_eq S)) with
    | haltOk h =>
      have : ((F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome)) = [] := by
        refine List.filter_eq_nil_iff.mpr (fun j _ => ?_)
        have : F.T.lookup j = none := back j (h _)
        rw [this]; exact fun h => by cases h
      unfold FState.endsF
      simp only [this, List.isEmpty_nil, ite_true]
  | dead =>
    cases (show Step13 _ _ .dead none from he S (State13.Alpha.of_eq S)) with
    | haltDead hsome hno =>
      -- every task sleeps
      have hsl : ∀ i t, S.T i = some t → AsleepAt S i t.st := by
        intro i t ht
        have hsus : t.st.Suspended := theorem2_dead_v13 hP.toCore13 hw (by
          rintro ⟨S₁, ha, hst⟩
          cases (show Step13 _ _ .dead none from he S₁ ha) with
          | haltDead _ hno => exact hno hst) ht
        exact suspended_asleep (P := P.spec cls lev) ht hsus (fun ⟨ℓ, S', h⟩ => hno ⟨ℓ, i, S', h⟩)
      obtain ⟨i, hi₀⟩ := hsome
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hi₀
      have hall := all (f := F.asleep R) (fun j u t hj ht => sleeps hj ht (hsl _ _ ht))
      unfold FState.endsF
      simp only [nonempty ht, hR, Bool.false_eq_true, ite_false]
      exact ite_eq_left hall
  | waits =>
    have hq : ∀ S₁, S.Alpha S₁ → Quiescent (P.spec cls lev) S₁ := he
    obtain ⟨⟨ℓ₀, o, h₀⟩, hinp⟩ := hq S (State13.Alpha.of_eq S)
    -- every task sleeps or listens
    have hsl : ∀ i t, S.T i = some t → AsleepAt S i t.st ∨ ∃ c, Listens P.D S i t c := by
      intro i t ht
      have one : ∀ {ℓ U}, TStep13 (P.spec cls lev) S ℓ i U → ∃ c, Listens P.D S i t c := by
        intro ℓ U h
        obtain ⟨c, v, rfl⟩ := hinp _ _ (.task h)
        obtain ⟨⟨t', ht', hl⟩, _⟩ := h.listens
        rw [ht] at ht'; cases ht'
        exact ⟨c, hl⟩
      have awake : t.st = .run ∨ (∃ Ξ A, t.st = .srch Ξ A) → ∃ c, Listens P.D S i t c := by
        intro hst
        obtain ⟨S₁, ha, _, ℓ, U, h, _⟩ := theorem2_v13 hP.toCore13 hw ht hst
        obtain ⟨c, v, rfl⟩ := (hq S₁ ha).2 _ _ (.task h)
        obtain ⟨f, hf, rfl⟩ := ha
        obtain ⟨⟨t', ht', hl⟩, _⟩ := h.listens
        rw [State13.renTasks_of ht] at ht'; cases ht'
        exact ⟨c, (listens_renTasks hf ht).mp hl⟩
      by_cases hst : ∃ ℓ U, TStep13 (P.spec cls lev) S ℓ i U
      · obtain ⟨ℓ, U, h⟩ := hst; exact .inr (one h)
      · cases hs : t.st with
        | run => exact .inr (awake (.inl hs))
        | srch Ξ A => exact .inr (awake (.inr ⟨_, _, hs⟩))
        | waitf _ | waitc _ | blk _ =>
          rw [← hs]
          exact .inl (suspended_asleep (P := P.spec cls lev) ht (by rw [hs]; trivial) hst)
    -- and one listens
    obtain ⟨i, t, c, ht, hl⟩ : ∃ i t c, S.T i = some t ∧ Listens P.D S i t c := by
      obtain ⟨c, v, rfl⟩ := hinp _ _ h₀
      cases h₀ with
      | task h => obtain ⟨⟨t, ht, hl⟩, _⟩ := h.listens; exact ⟨_, t, c, ht, hl⟩
    obtain ⟨t', ht', _⟩ := hi.T_some ht
    have hl' := hi.listens ht ht' hl
    have ht' : F.T.lookup (d.π.f i) = some t' := ht'
    have hnot : ¬ ((F.T.map Prod.fst).filter (fun i => (F.T.lookup i).isSome)).all
        (fun i => match F.T.lookup i with | some t => F.asleep R i t | none => true) = true := by
      intro h
      have := List.all_eq_true.mp h (d.π.f i) (List.mem_filter.mpr ⟨key_of_lookup ht', by rw [ht']; rfl⟩)
      rw [ht'] at this
      have := (asleepF_sound hR this).2
      rw [hl'.run] at this; exact this
    have hall := all (f := fun j u => F.asleep R j u || (F.listens P.D j u).isSome) (fun j u t hj ht => by
      rcases hsl _ _ ht with h | ⟨c, h⟩
      · rw [sleeps hj ht h]; rfl
      · have hj' : F.den.T (d.π.f (d.π.g j)) = some u := by rw [d.π.fg j]; exact hj
        have := hi.listens ht hj' h
        rw [d.π.fg j] at this
        rw [listensF_iff.mpr this, Option.isSome_some, Bool.or_true])
    unfold FState.endsF
    simp only [nonempty ht, hR, Bool.false_eq_true, ite_false]
    exact (ite_eq_right hnot).trans (ite_eq_left hall)

/-- **No run leads out of the chart.** -/
theorem fed_covered (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps)
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts)
    (hl : ∀ (k : Nat) (N : Spot), l[k]? = some N → N.Reached P cls lev early P₀ w₀ ps) {edge : Nat → Ident → Bool → Option Edge}
    {skip : Nat → Option Edge} (hok : ∀ (k : Nat) (N : Spot), l[k]? = some N → stateOk P σ early ps exts l (edge k) (skip k) N = true)
    {S U : State13} {w w' : List (Name × Term)} {ls : List Label13} (hs : Fed (P.spec cls lev) early S w ls U w') :
    ∀ {T : List Label13}, Reached P cls lev early P₀ w₀ ps S T w → l.Has P.D S T w →
      l.Has P.D U (T ++ ls.filter Label13.visible) w' ∧ Reached P cls lev early P₀ w₀ ps U (T ++ ls.filter Label13.visible) w' := by
  have cons : ∀ (T : List Label13) (ℓ : Label13) (ls : List Label13),
      T ++ seenLabels ℓ ++ ls.filter Label13.visible = T ++ (ℓ :: ls).filter Label13.visible := by
    intro T ℓ ls
    rw [List.append_assoc]
    exact congrArg (T ++ ·) (List.filter_append (p := Label13.visible) [ℓ] ls).symm
  induction hs with
  | nil => intro T hS hh; rw [List.filter_nil, List.append_nil]; exact ⟨hh, hS⟩
  | own h₁ hn _ ih =>
    intro T hS hh
    cases h₁ with
    | task hs =>
      obtain ⟨k, F, d, hk, hi⟩ := hh
      have := ih (hS.own hP hI hs hn) (step_covered (N := ⟨F, T, _⟩) hP hσ hI hext hl hS (hl k _ hk) hi (hok k _ hk) hs hn)
      rw [cons] at this; exact this
  | give hq h₁ _ ih =>
    intro T hS hh
    cases h₁ with
    | task hs =>
      obtain ⟨k, F, d, hk, hi⟩ := hh
      have := ih (hS.give hP hI hq hs) (give_covered (N := ⟨F, T, _⟩) hP hσ hI hext hl hS (hl k _ hk) hi (hok k _ hk) rfl
        (hq.imp id (endsF_complete hP hσ hS (hl k _ hk) hi (hok k _ hk))) hs)
      rw [cons] at this; exact this
  | skip he hq hn _ ih =>
    intro T hS hh
    obtain ⟨k, F, d, hk, hi⟩ := hh
    exact ih (hS.skip he hq hn) (skip_covered (N := ⟨F, T, _⟩) hext hl (hl k _ hk) hi (hok k _ hk) rfl he
      (endsF_complete hP hσ hS (hl k _ hk) hi (hok k _ hk) hq) hn)

theorem Spot.endF_iff {D : Decls} {N : Spot} {e : End} :
    N.endF D early = some e ↔ N.state.endsF D = some e ∧ (early = false → e = .waits → N.left = []) := by
  unfold Spot.endF
  split
  · rename_i h
    rw [h]
    split
    · rename_i hc
      constructor
      · intro e; cases e; exact ⟨rfl, fun he _ => hc.resolve_left (by rw [he]; exact fun h => by cases h)⟩
      · rintro ⟨h, _⟩; exact h
    · rename_i hc
      constructor
      · intro e; cases e
      · rintro ⟨h, h'⟩
        cases h
        refine (hc ?_).elim
        cases early with
        | true => exact .inl rfl
        | false => exact .inr (h' rfl rfl)
  · rename_i h
    exact ⟨fun he => ⟨he, fun _ e => (h (by rw [he, e])).elim⟩, fun he => he.1⟩

/-- **`tracesF` finds exactly the traces that the program has with these values from the environment**: for every program that satisfies the
standing hypotheses of §4 and every well-typed initial process, whoever has made the atlas. -/
theorem tracesF_exact (hP : P.Standing13 cls lev) (hσ : ∀ Δ, σ.Ok (P.spec cls lev) Δ) (hI : P.InstOn cls ps)
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed) (hv : P₀.ValInst)
    (hp : refsOn ps P₀.refs) {A : Atlas} {Ts : List (List Label13 × End)} (h : tracesF P σ early P₀ w₀ ps exts A = some Ts) (T : List Label13)
    (e : End) : (T, e) ∈ Ts ↔ IsFedTrace (P.spec cls lev) P₀ early w₀ T e := by
  unfold tracesF at h
  split at h
  case isFalse => cases h
  rename_i hin
  have h0 : Reached P cls lev early P₀ w₀ ps (State13.initial P₀ 0) [] w₀ :=
    ⟨⟨[], .nil, rfl⟩, ⟨_, initial_v13 hP.toCore13 ht hc hv 0⟩, initial_ends P₀ 0, initial_instOn hp 0,
      fun p hp => (hσ NCtx.empty).input _ _ (List.all_eq_true.mp hin p hp)⟩
  split at h
  case h_2 => cases h
  rename_i l hchart
  split at h
  case isFalse => cases h
  rename_i hall
  cases h
  obtain ⟨hl, hfirst⟩ := chartF_reached (P₀ := P₀) (w₀ := w₀) hP hσ hI A.origins _ l (by
    intro k p hk
    cases k with
    | zero =>
      cases hk
      show Reached P cls lev early P₀ w₀ ps (FState.initial P₀).den [] w₀
      rw [FState.initial_den]; exact h0
    | succ k => cases hk) hchart
  have hok : ∀ (k : Nat) (N : Spot), l[k]? = some N → stateOk P σ early ps exts l (A.edge k) (A.skip k) N = true := by
    intro k p hk
    have hlt : k < l.size := by
      rcases Nat.lt_or_ge k l.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hk; cases hk
    have := List.all_eq_true.mp hall k (List.mem_range.mpr hlt)
    rw [hk] at this; exact this
  have hfirst := hfirst ⟨FState.initial P₀, [], w₀⟩ rfl
  constructor
  · intro hm
    obtain ⟨N, hN, he⟩ := List.mem_filterMap.mp hm
    obtain ⟨e', he', e₂⟩ := Option.map_eq_some_iff.mp he
    cases e₂
    obtain ⟨k, hk⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hN)
    obtain ⟨ls, hs, hT⟩ := (hl k _ hk).steps
    obtain ⟨he', hw⟩ := Spot.endF_iff.mp he'
    exact ⟨ls, N.state.den, N.left, hs, StreamLog.Reached.endsF hP (hl k _ hk) he', hw, hT⟩
  · rintro ⟨ls, S, w', hs, he, hw, rfl⟩
    obtain ⟨⟨k, F, d, hk, hi⟩, hS⟩ := fed_covered hP hσ hI hext hl hok hs h0
      ⟨0, _, ⟨Ren.id, Ren.id, Ren.id⟩, hfirst, by rw [FState.initial_den]; exact .initial P.D P₀⟩
    rw [List.nil_append] at hk hS
    have := Spot.endF_iff.mpr ⟨endsF_complete hP hσ hS (hl k _ hk) hi (hok k _ hk) he, hw⟩
    refine List.mem_filterMap.mpr ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk), ?_⟩
    simp only [this, Option.map_some]

end Exact

section Theorems

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {rank : Sym → Nat}

/-- **The theorem in one piece.** For a program that satisfies the standing hypotheses of §4, with the order of §1.2, and a well-typed initial
process: if `tracesF` accepts an exploration, whoever has made it and with whatever bounds, the traces that it names are exactly those that
the specification allows, of all traces whose inputs are the first ones of the list `w`: those that end with `✓` or `δ`, and those of runs that
wait for the environment (§3.2). Without values (`w = []`) these are all traces without an input. `ps` are the type parameters that the
instances in the program change, and `exts` has the channels of the environment. -/
theorem traces_exact (hP : P.Standing13 cls ℓ)
    (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons)
    {okIn : Name → Term → Bool} (hin : InOk P okIn) {P₀ : Proc} (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed)
    (hv : P₀.ValInst) {ps : List TParam} (hI : P.InstOn cls ps) (hp : refsOn ps P₀.refs) {exts : List Name}
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) {w : List (Name × Term)} {fuel depth low : Nat} {A : Atlas} {Ts : List (List Label13 × End)}
    (h : tracesF P (standard P cons rank cls fuel depth okIn ℓ low) true P₀ w ps exts A = some Ts) (T : List Label13) (e : End) :
    (T, e) ∈ Ts ↔ IsTrace (P.spec cls ℓ) P₀ T e ∧ inputs T <+: w :=
  (tracesF_exact hP (standard_ok hP hlt hcons hin fuel depth low) hI hext ht hc hv hp h T e).trans isFedTrace_early

/-- **The same for the line protocol**, in which a value comes when the program waits, and is left out if no task listens for it: the traces are
exactly those of the runs that `streamlog run` may show for the input `w` (`IsFedTrace`). -/
theorem fed_exact (hP : P.Standing13 cls ℓ)
    (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) {cons : List Sym} (hcons : ∀ g, P.D.conSig g ≠ none → g ∈ cons)
    {okIn : Name → Term → Bool} (hin : InOk P okIn) {P₀ : Proc} (ht : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (hc : P₀.TClosed)
    (hv : P₀.ValInst) {ps : List TParam} (hI : P.InstOn cls ps) (hp : refsOn ps P₀.refs) {exts : List Name}
    (hext : ∀ n, P.D.ext n ≠ none → n ∈ exts) {w : List (Name × Term)} {fuel depth low : Nat} {A : Atlas} {Ts : List (List Label13 × End)}
    (h : tracesF P (standard P cons rank cls fuel depth okIn ℓ low) false P₀ w ps exts A = some Ts) (T : List Label13) (e : End) :
    (T, e) ∈ Ts ↔ IsFedTrace (P.spec cls ℓ) P₀ false w T e :=
  tracesF_exact hP (standard_ok hP hlt hcons hin fuel depth low) hI hext ht hc hv hp h T e

end Theorems

end StreamLog
