/-
StreamLog v0.13.14, §3.3: **one step of a state, as a function that computes**.

A step is a rule taken by one task, followed by settling. `stepF` is told which task, and the little that the rules leave open
(`Choice`); everything else it computes. If it gives a label and a state, the rules of §3.3 allow this step (`stepF_sound`). It gives
nothing where no rule applies, and where it cannot decide: if the steps for a search below are not enough, or at a bulk query whose search does
not end in time and whose rounds do not (`bulkSet`).
-/
import StreamLog.Fixpoint

namespace StreamLog

/-- What the rules leave open in a step: the task; whether a send that could go either way fails (R-SEND or R-SEND-GONE at an
abandoned channel that somebody still names, §3.3); and the value of an input. -/
structure Choice where
  task : Ident
  gone : Bool := false
  input : Option Term := none
  /-- The identities of new tasks, the first one of a new group as well; they have to be free. Without them the next ones above all. -/
  ids : Option (Nat × Nat) := none
  /-- New names from this number on; they have to be free. -/
  names : Option Nat := none

/-- What is given for a whole run: the order of the constructors, the clauses, what is known of searches below, and the inputs
that may come. -/
structure Setting where
  rank : Sym → Nat
  cls : Sym → List (List Var × Goal)
  neg : PredSym → List Term → Option NegOutcome
  col : PredSym → List Term → Nat → Option AggOutcome
  okIn : Name → Term → Bool
  /-- The bulk answers by rounds (`byRoundsF`), where they are found. -/
  rounds : Term → Ref → List Term → Option (List Term) := fun _ _ _ => none
  /-- So many steps may the search for a bulk query take. -/
  fuel : Nat := 0
  /-- New names are at least this; above every name of the program, they meet none of it. -/
  low : Nat := 0

/-! ### Errors -/

/-- R-SEND-GONE. -/
def goneF (S : FState) (R : List Name) (k : Term) : Option Err :=
  match k with
  | .name k =>
    match S.baseF k with
    | some (c, _) => if S.abandonedF R c then some .closed else none
    | none => none
  | _ => none

/-- R-RECV-END. -/
def endF (S : FState) (R : List Name) (k : Term) : Option Err :=
  match k with
  | .name k =>
    match S.baseF k with
    | some (c, mb) =>
      if mb.q.isEmpty && S.closedF R c then
        match mb.mark with | none => some .closed | some e => some (.poisoned e)
      else none
    | none => none
  | _ => none

/-- R-ON-ERR. -/
def onErrF (S : FState) (R : List Name) (k : Term) : Option Err :=
  match k with
  | .name k =>
    match S.baseF k with
    | some (c, mb) =>
      if mb.q.isEmpty && S.closedF R c then
        match mb.mark with | none => none | some e => some (.poisoned e)
      else none
    | none => none
  | _ => none

/-- The error that a task raises, if it raises one. -/
def raisesF (rank : Sym → Nat) (S : FState) (R : List Name) (t : Task) : Option Err :=
  match t.st, t.proc with
  | .run, .act (.unify a b) _ => match unify [a] [b] with | none => some .fail | some _ => none
  | .run, .act (.wait (.name φ) _) _ =>
    match S.Φ.lookup φ with | some (.err e) => some (.poisoned e) | _ => none
  | .run, .act (.send k _) _ => goneF S R k
  | .run, .act (.sendc k _ _) _ => goneF S R k
  | .run, .act (.recv k _) _ => endF S R k
  | .run, .recvc k _ _ _ => endF S R k
  | .run, .on k _ _ _ _ => onErrF S R k
  | .srch [] _, .act (.once _ _) _ => some .fail
  | .srch [] A, .act (.all .dfs d _ _ _) _ =>
    match setOf rank A with
    | some ws => match unify [d] [.setv ws] with | none => some .fail | some _ => none
    | none => none
  | _, _ => none

section Raise

variable {P : Program} {S : FState} {R : List Name}

theorem goneF_sound (hR : S.reachF = some R) {Q₀ Q : Proc} {k t : Term} {ws : List Cap} {e : Err}
    (hview : Q₀.sendView = some (k, t, ws, Q)) (h : goneF S R k = some e) : Raises13 P S.den ⟨Q₀, .run⟩ e := by
  unfold goneF at h
  split at h
  · split at h
    · rename_i c mb hb
      obtain ⟨hm, hbase⟩ := FState.baseF_sound hb
      split at h
      · rename_i ha
        cases h
        exact .sendGone hview hm hbase ((FState.abandonedF_iff hR c).mp ha)
      · cases h
    · cases h
  · cases h

theorem endF_sound (hR : S.reachF = some R) {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var} {e : Err}
    (hview : Q₀.recvView = some (k, x, ys, Q)) (h : endF S R k = some e) : Raises13 P S.den ⟨Q₀, .run⟩ e := by
  unfold endF at h
  split at h
  · split at h
    · rename_i c mb hb
      obtain ⟨hm, hbase⟩ := FState.baseF_sound hb
      split at h
      · rename_i hc
        rw [Bool.and_eq_true, List.isEmpty_iff] at hc
        have hcl := (FState.closedF_iff hR c).mp hc.2
        split at h
        · rename_i hk; cases h; exact .recvEnd hview hm hbase hc.1 hcl hk
        · rename_i hk; cases h; exact .recvEndErr hview hm hbase hc.1 hcl hk
      · cases h
    · cases h
  · cases h

theorem onErrF_sound (hR : S.reachF = some R) {Q₁ Q₂ : Proc} {k : Term} {x : Var} {ys : List Var} {e : Err}
    (h : onErrF S R k = some e) : Raises13 P S.den ⟨.on k x ys Q₁ Q₂, .run⟩ e := by
  unfold onErrF at h
  split at h
  · split at h
    · rename_i c mb hb
      obtain ⟨hm, hbase⟩ := FState.baseF_sound hb
      split at h
      · rename_i hc
        rw [Bool.and_eq_true, List.isEmpty_iff] at hc
        have hcl := (FState.closedF_iff hR c).mp hc.2
        split at h
        · cases h
        · rename_i hk; cases h; exact .onErr hm hbase hc.1 hcl hk
      · cases h
    · cases h
  · cases h

/-- **What `raisesF` says is raised by the rules.** -/
theorem raisesF_sound {rank : Sym → Nat} (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w) (hR : S.reachF = some R)
    {t : Task} {e : Err} (h : raisesF rank S R t = some e) : Raises13 P S.den t e := by
  obtain ⟨Q₀, s⟩ := t
  unfold raisesF at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hu; cases h; exact .unifyFail (unify_none hu)
    · cases h
  · split at h
    · rename_i hφ; cases h; exact .waitErr hφ
    · cases h
  · exact goneF_sound hR rfl h
  · exact goneF_sound hR rfl h
  · exact endF_sound hR rfl h
  · exact endF_sound hR rfl h
  · exact onErrF_sound hR h
  · cases h; exact .onceNo
  · split at h
    · rename_i ws hws
      split at h
      · rename_i hu
        cases h
        obtain ⟨h₁, h₂⟩ := setOf_iff.mp hws
        exact .allFail ⟨ws, rfl, h₁.imp (hlt _ _).mpr, h₂⟩ (unify_none hu)
      · cases h
    · cases h
  · cases h

end Raise

/-! ### Bulk queries -/

/-- The task stands at `d = tabled all(t : p(ū))`, or at `@gpu all`. -/
def bulkOf (t : Task) : Option (Term × Term × Ref × List Term × Proc) :=
  match t.st, t.proc with
  | .run, .act (.all .tabled d t (.user p) ū) Q => some (d, t, p, ū, Q)
  | .run, .act (.all .gpu d t (.user p) ū) Q => some (d, t, p, ū, Q)
  | _, _ => none

theorem bulkOf_some {t : Task} {d u : Term} {p : Ref} {ū : List Term} {Q : Proc} (h : bulkOf t = some (d, u, p, ū, Q)) :
    ∃ kd, kd ≠ .dfs ∧ t = ⟨.act (.all kd d u (.user p) ū) Q, .run⟩ := by
  obtain ⟨Q₀, s⟩ := t
  unfold bulkOf at h
  split at h
  · rename_i h₁ h₂; cases h; dsimp only at h₁ h₂; subst h₁; subst h₂; exact ⟨.tabled, by simp, rfl⟩
  · rename_i h₁ h₂; cases h; dsimp only at h₁ h₂; subst h₁; subst h₂; exact ⟨.gpu, by simp, rfl⟩
  · cases h

/-- The set that the query gives: by rounds, or else by its search. -/
def bulkSet (P : Program) (σ : Setting) (u : Term) (p : Ref) (ū : List Term) : Option (List Term) :=
  match σ.rounds u p ū with
  | some A => setOf σ.rank A
  | none => bulkF P σ.rank σ.cls σ.neg σ.col σ.fuel u p ū

/-- R-GPU-ALL and R-TAB-ALL. -/
def bulkStepF (P : Program) (σ : Setting) (S : FState) (t : Task) : Option Out :=
  match bulkOf t with
  | some (d, u, p, ū, Q) =>
    (bulkSet P σ u p ū).bind (fun ws =>
      (unify [d] [.setv ws]).map (fun θ => (.tau, S.Φ, S.M, ⟨Q.subst θ, .run⟩)))
  | none => none

/-- R-GPU-FAIL and R-TAB-FAIL. -/
def bulkErrF (P : Program) (σ : Setting) (t : Task) : Option Err :=
  match bulkOf t with
  | some (d, u, p, ū, _) =>
    (bulkSet P σ u p ū).bind (fun ws =>
      match unify [d] [.setv ws] with | none => some .fail | some _ => none)
  | none => none

/-! ### The step -/

/-- The step of a task by itself. -/
def localF (P : Program) (σ : Setting) (S : FState) (R : List Name) (ch : Choice) (t : Task) : Option Out :=
  if (bulkOf t).isSome then bulkStepF P σ S t else
  match t.st with
  | .run => runF P S R ch.task σ.okIn ch.input
      (ch.names.getD <| max σ.low <| above (S.Φ.map Prod.fst ++ S.M.map Prod.fst ++ S.occursF ++ S.T.flatMap (fun p => p.2.proc.bn) ++
        S.M.flatMap (fun p => match p.2.ends with | some (cp, cm) => [cp, cm] | none => []))) t.proc
  | .srch Ξ A => searchF P S σ.rank σ.cls σ.neg σ.col t.proc Ξ A
  | s => wakeF S R t.proc s

/-- The state after an error, before settling (R-ERROR). -/
def errorF (S : FState) (i : Ident) (t : Task) (e : Err) : Option (Label13 × FState) :=
  match S.grp.lookup i with
  | none => some (.err e, { S with Φ := S.poisonF t.proc e, M := S.markMF t.proc e, T := dropL S.T i })
  | some g => (S.markGF g e).map (fun G' =>
      (.caught e, { S with Φ := S.poisonF t.proc e, M := S.markMF t.proc e, T := dropL S.T i, G := G' }))

/-- The rule that the task takes, before settling: with `j` and `k` for new tasks and `h` for a new group. -/
def ruleAt (P : Program) (σ : Setting) (S : FState) (ch : Choice) (j k : Ident) (h : GName) : Option (Label13 × FState) :=
  match S.T.lookup ch.task, S.reachF with
  | some t, some R =>
    let i := ch.task
    if (S.T.lookup j).isSome || (S.T.lookup k).isSome || decide (j = k) || (S.G.lookup h).isSome then none
    else if S.doomedF i then
      match t.st with
      | .run | .srch _ _ =>
        some (.tau, { S with Φ := S.poisonF t.proc .aborted, M := S.markMF t.proc .aborted, T := dropL S.T i })
      | _ => some (.tau, { S with T := setL S.T i ⟨t.proc, .run⟩ })
    else if ch.gone then (raisesF σ.rank S R t).bind (errorF S i t)
    else match t with
      | ⟨.nil, .run⟩ => some (.tau, { S with T := dropL S.T i })
      | ⟨.par Q₁ Q₂, .run⟩ =>
        some (.tau, { S with
          T := setL (setL (dropL S.T i) j ⟨Q₁, .run⟩) k ⟨Q₂, .run⟩
          grp := match S.grp.lookup i with
            | some g => setL (setL S.grp j g) k g
            | none => dropL (dropL S.grp j) k })
      | ⟨.act (.spawn q es) Q, .run⟩ =>
        some (.tau, { S with
          T := setL (setL S.T i ⟨Q, .run⟩) j ⟨.act (.call q es) .nil, .run⟩
          grp := match S.grp.lookup i with | some g => setL S.grp j g | none => dropL S.grp j })
      | ⟨.act (.group (.fut φ) q es) Q, .run⟩ =>
        some (.tau, { S with
          T := setL (setL S.T i ⟨Q, .run⟩) j ⟨.act (.call q es) .nil, .run⟩
          G := setL S.G h ⟨S.grp.lookup i, φ, none⟩
          grp := setL S.grp j h })
      | t =>
        match localF P σ S R ch t with
        | some (ℓ, Φ', M', t') => some (ℓ, { S with Φ := Φ', M := M', T := setL S.T i t' })
        | none => ((raisesF σ.rank S R t).or (bulkErrF P σ t)).bind (errorF S i t)
  | _, _ => none

/-- The rule, with the identities that the choice gives, or the next ones above all. -/
def ruleF (P : Program) (σ : Setting) (S : FState) (ch : Choice) : Option (Label13 × FState) :=
  match ch.ids with
  | some (j, k) => ruleAt P σ S ch j k j
  | none => ruleAt P σ S ch (above (S.T.map Prod.fst)) (above (S.T.map Prod.fst) + 1) (above (S.G.map Prod.fst))

/-- **One step**: the rule, and settling. -/
def stepF (P : Program) (σ : Setting) (S : FState) (ch : Choice) : Option (Label13 × FState) :=
  match ruleF P σ S ch with
  | some (ℓ, S₁) => S₁.settleF.map (fun S' => (ℓ, S'))
  | none => none

/-! ### The step is one by the rules -/

/-- What `Setting` has to be for the program. -/
structure Setting.Ok (P : Program) (Δ : NCtx) (σ : Setting) : Prop where
  lt : ∀ v w, P.lt v w ↔ Term.Prec σ.rank v w
  clauses : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D σ.cls p cs
  procs : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B
  knows : Knows P Δ σ.neg σ.col
  input : InOk P σ.okIn
  rounds : ∀ u p ū A, P.D.gpuEligible p.sym → RInst.Typed P.D (p.sym, P.D.relArgs p.sym ū) → σ.rounds u p ū = some A →
    ∀ v, v ∈ A ↔ BulkAns P u p.sym ū v

/-- What a task of a well-typed state is: its calls stand at instances, its search is well-moded, and a search for its bulk query that
ends finds the bulk answers (Theorem 4(b)). -/
structure TaskOk (P : Program) (Δ : NCtx) (t : Task) : Prop where
  call : CallOk P t.proc
  search : ∀ Ξ A, t.st = .srch Ξ A → HeadOk P Δ Ξ
  bulk : ∀ kd d u p ū Q, kd ≠ .dfs → t = ⟨.act (.all kd d u (.user p) ū) Q, .run⟩ →
    CollectsBulk P d u p ū Q ∧ RootOk P Δ (.user p) ū ∧ P.D.gpuEligible p.sym ∧
      RInst.Typed P.D (p.sym, P.D.relArgs p.sym ū)

section Sound

variable {P : Program} {σ : Setting} {S : FState} {Δ : NCtx}

theorem bulkSet_sound (hP : P.Ok) (hσ : σ.Ok P Δ) {kd : AllKind} {d u : Term} {p : Ref} {ū : List Term} {Q : Proc} (hkd : kd ≠ .dfs)
    (ht : TaskOk P Δ ⟨.act (.all kd d u (.user p) ū) Q, .run⟩) {ws : List Term} (h : bulkSet P σ u p ū = some ws) :
    SetOf P (BulkAns P u p.sym ū) (.setv ws) := by
  obtain ⟨hc, hr, he, hty⟩ := ht.bulk kd d u p ū Q hkd rfl
  unfold bulkSet at h
  split at h
  · rename_i A hA
    obtain ⟨h₁, h₂⟩ := setOf_iff.mp h
    exact ⟨ws, rfl, h₁.imp (hσ.lt _ _).mpr, fun v => (h₂ v).trans (hσ.rounds u p ū A he hty hA v)⟩
  · exact bulkF_sound hP hσ.lt hσ.clauses hσ.knows hr hc h

theorem bulkStepF_sound (hP : P.Ok) (hσ : σ.Ok P Δ) {i : Ident} {t : Task} {o : Out} (ht : TaskOk P Δ t)
    (h : bulkStepF P σ S t = some o) : Right P S i t o := by
  unfold bulkStepF at h
  split at h
  · rename_i d u p ū Q hb
    obtain ⟨kd, hkd, e⟩ := bulkOf_some hb
    obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨θ, hθ, rfl⟩ := of_map h
    subst e
    exact .bulkAll hkd (bulkSet_sound hP hσ hkd ht hws) (unify_some hθ)
  · cases h

theorem bulkErrF_sound (hP : P.Ok) (hσ : σ.Ok P Δ) {t : Task} {e : Err} (ht : TaskOk P Δ t)
    (h : bulkErrF P σ t = some e) : Raises13 P S.den t e := by
  unfold bulkErrF at h
  split at h
  · rename_i d u p ū Q hb
    obtain ⟨kd, hkd, e'⟩ := bulkOf_some hb
    obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hu
      cases h
      subst e'
      exact .bulkFail hkd (bulkSet_sound hP hσ hkd ht hws) (unify_none hu)
    · cases h
  · cases h

theorem localF_sound (hP : P.Ok) (hσ : σ.Ok P Δ) {R : List Name} (hR : S.reachF = some R) {ch : Choice} {t : Task} {o : Out}
    (ht : TaskOk P Δ t) (h : localF P σ S R ch t = some o) : Right P S ch.task t o := by
  unfold localF at h
  split at h
  · exact bulkStepF_sound hP hσ ht h
  obtain ⟨Q₀, s⟩ := t
  dsimp only at h
  split at h
  · exact runF_sound hR hσ.procs hσ.input ht.call h
  · exact searchF_sound hσ.lt hσ.clauses hσ.knows (ht.search _ _ rfl) h
  · exact wakeF_sound hR h

theorem den_T_set (S : FState) (i : Ident) (t : Task) :
    (fun k => (setL S.T i t).lookup k) = setAt S.den.T i (some t) := lookup_setL S.T i t

theorem den_T_drop (S : FState) (i : Ident) : (fun k => (dropL S.T i).lookup k) = setAt S.den.T i none :=
  lookup_dropL S.T i

theorem lookup_above {α : Type} (l : List (Nat × α)) (n : Nat) (h : above (l.map Prod.fst) ≤ n) :
    l.lookup n = none := by
  cases e : l.lookup n with
  | none => rfl
  | some a =>
    have := lt_above (key_of_lookup e)
    omega

theorem errorF_sound {i : Ident} {t : Task} {e : Err} {ℓ : Label13} {S' : FState} (ht : S.T.lookup i = some t)
    (hd : ¬ Doomed S.den i) (hr : Raises13 P S.den t e) (h : errorF S i t e = some (ℓ, S')) :
    Rule13 P S.den ℓ i S'.den := by
  unfold errorF at h
  split at h
  · rename_i hg
    cases h
    have e₁ : FState.den { S with Φ := S.poisonF t.proc e, M := S.markMF t.proc e, T := dropL S.T i } =
        { S.den with Φ := poison S.den.Φ t.proc e, M := markM S.den.M t.proc e, T := setAt S.den.T i none } :=
      State13.eq_of (S.poisonF_den t.proc e) (S.markMF_den t.proc e) (den_T_drop S i) rfl rfl
    rw [e₁]
    exact .error ht hd hr hg
  · rename_i g hg
    obtain ⟨G', hG, e₀⟩ := of_map h
    cases e₀
    have e₁ : FState.den { S with Φ := S.poisonF t.proc e, M := S.markMF t.proc e, T := dropL S.T i, G := G' } =
        { S.den with Φ := poison S.den.Φ t.proc e, M := markM S.den.M t.proc e, T := setAt S.den.T i none,
                     G := markG S.den g e } :=
      State13.eq_of (S.poisonF_den t.proc e) (S.markMF_den t.proc e) (den_T_drop S i) (FState.markGF_den hG) rfl
    rw [e₁]
    exact .caught ht hd hr hg

theorem raise_sound (hσ : σ.Ok P Δ) {R : List Name} (hR : S.reachF = some R) {i : Ident} {t : Task} {ℓ : Label13}
    {S' : FState} (ht : S.T.lookup i = some t) (hd : ¬ Doomed S.den i)
    (h : (raisesF σ.rank S R t).bind (errorF S i t) = some (ℓ, S')) : Rule13 P S.den ℓ i S'.den := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  exact errorF_sound ht hd (raisesF_sound hσ.lt hR he) h

/-- **What `ruleAt` computes is a rule of §3.3**, whatever identities it is given: it looks whether they are free. -/
theorem ruleAt_sound (hP : P.Ok) (hσ : σ.Ok P Δ) (hS : ∀ i t, S.den.T i = some t → TaskOk P Δ t) {ch : Choice} {j k : Ident}
    {h₀ : GName} {ℓ : Label13} {S' : FState} (h : ruleAt P σ S ch j k h₀ = some (ℓ, S')) : Rule13 P S.den ℓ ch.task S'.den := by
  unfold ruleAt at h
  split at h
  · rename_i t R ht hR
    dsimp only at h
    split at h
    · cases h
    rename_i hfree
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hfree
    obtain ⟨⟨⟨hj, hk⟩, hjk⟩, hh⟩ := hfree
    split at h
    · -- a doomed task
      rename_i hd
      have hd' := (S.doomedF_iff ch.task).mp hd
      obtain ⟨Q, s⟩ := t
      have hkill : (s = .run ∨ ∃ Ξ A, s = .srch Ξ A) → Rule13 P S.den .tau ch.task (FState.den
          { S with Φ := S.poisonF Q .aborted, M := S.markMF Q .aborted, T := dropL S.T ch.task }) := by
        intro hs
        have e₁ : FState.den { S with Φ := S.poisonF Q .aborted, M := S.markMF Q .aborted, T := dropL S.T ch.task } =
            { S.den with Φ := poison S.den.Φ Q .aborted, M := markM S.den.M Q .aborted,
                         T := setAt S.den.T ch.task none } :=
          State13.eq_of (S.poisonF_den Q _) (S.markMF_den Q _) (den_T_drop S _) rfl rfl
        rw [e₁]
        exact .kill ht hs hd'
      have hwake : ((∃ φ, s = .waitf φ) ∨ (∃ c, s = .waitc c) ∨ (∃ c, s = .blk c)) → Rule13 P S.den .tau ch.task
          (FState.den { S with T := setL S.T ch.task ⟨Q, .run⟩ }) := by
        intro hs
        have e₁ : FState.den { S with T := setL S.T ch.task ⟨Q, .run⟩ } =
            { S.den with T := setAt S.den.T ch.task (some ⟨Q, .run⟩) } :=
          State13.eq_of rfl rfl (den_T_set S _ _) rfl rfl
        rw [e₁]
        exact .wakeDoomed ht hs hd'
      cases s with
      | run => cases h; exact hkill (.inl rfl)
      | srch Ξ A => cases h; exact hkill (.inr ⟨_, _, rfl⟩)
      | waitf φ => cases h; exact hwake (.inl ⟨_, rfl⟩)
      | waitc c => cases h; exact hwake (.inr (.inl ⟨_, rfl⟩))
      | blk c => cases h; exact hwake (.inr (.inr ⟨_, rfl⟩))
    · rename_i hd
      have hd' : ¬ Doomed S.den ch.task := fun hx => hd ((S.doomedF_iff ch.task).mpr hx)
      split at h
      · exact raise_sound hσ hR ht hd' h
      · split at h
        · -- R-END
          cases h
          have e₁ : FState.den { S with T := dropL S.T ch.task } =
              { S.den with T := setAt S.den.T ch.task none } := State13.eq_of rfl rfl (den_T_drop S _) rfl rfl
          rw [e₁]
          exact .done ht hd'
        · -- R-PAR
          rename_i Q₁ Q₂
          cases h
          have e₁ : FState.den { S with
              T := setL (setL (dropL S.T ch.task) j ⟨Q₁, .run⟩)
                k ⟨Q₂, .run⟩
              grp := match S.grp.lookup ch.task with
                | some g => setL (setL S.grp j g) k g
                | none => dropL (dropL S.grp j) k } =
              { S.den with
                T := setAt (setAt (setAt S.den.T ch.task none) j (some ⟨Q₁, .run⟩))
                  k (some ⟨Q₂, .run⟩)
                grp := setAt (setAt S.den.grp j (S.den.grp ch.task))
                  k (S.den.grp ch.task) } := by
            refine State13.eq_of rfl rfl ?_ rfl ?_
            · show (fun k => List.lookup k _) = _
              rw [lookup_setL, lookup_setL, lookup_dropL]
              rfl
            · show (fun k => List.lookup k _) = _
              cases hg : S.grp.lookup ch.task with
              | some g =>
                have hg' : S.den.grp ch.task = some g := hg
                dsimp only
                rw [lookup_setL, lookup_setL, hg']
                rfl
              | none =>
                have hg' : S.den.grp ch.task = none := hg
                dsimp only
                rw [lookup_dropL, lookup_dropL, hg']
                rfl
          rw [e₁]
          exact .par ht hd' hj hk hjk
        · -- R-SPAWN
          rename_i q es Q
          cases h
          have e₁ : FState.den { S with
              T := setL (setL S.T ch.task ⟨Q, .run⟩) j ⟨.act (.call q es) .nil, .run⟩
              grp := match S.grp.lookup ch.task with
                | some g => setL S.grp j g
                | none => dropL S.grp j } =
              { S.den with
                T := setAt (setAt S.den.T ch.task (some ⟨Q, .run⟩)) j
                  (some ⟨.act (.call q es) .nil, .run⟩)
                grp := setAt S.den.grp j (S.den.grp ch.task) } := by
            refine State13.eq_of rfl rfl ?_ rfl ?_
            · show (fun k => List.lookup k _) = _
              rw [lookup_setL, lookup_setL]
              rfl
            · show (fun k => List.lookup k _) = _
              cases hg : S.grp.lookup ch.task with
              | some g =>
                have hg' : S.den.grp ch.task = some g := hg
                dsimp only
                rw [lookup_setL, hg']
                rfl
              | none =>
                have hg' : S.den.grp ch.task = none := hg
                dsimp only
                rw [lookup_dropL, hg']
                rfl
          rw [e₁]
          exact .spawn ht hd' hj
        · -- R-GROUP
          rename_i φ q es Q
          cases h
          have e₁ : FState.den { S with
              T := setL (setL S.T ch.task ⟨Q, .run⟩) j ⟨.act (.call q es) .nil, .run⟩
              G := setL S.G h₀ ⟨S.grp.lookup ch.task, φ, none⟩
              grp := setL S.grp j h₀ } =
              { S.den with
                T := setAt (setAt S.den.T ch.task (some ⟨Q, .run⟩)) j
                  (some ⟨.act (.call q es) .nil, .run⟩)
                G := setAt S.den.G h₀ (some ⟨S.den.grp ch.task, φ, none⟩)
                grp := setAt S.den.grp j (some h₀) } := by
            refine State13.eq_of rfl rfl ?_ ?_ ?_
            · show (fun k => List.lookup k _) = _
              rw [lookup_setL, lookup_setL]
              rfl
            · exact lookup_setL S.G _ _
            · exact lookup_setL S.grp _ _
          rw [e₁]
          exact .group ht hd' hj hh
        · split at h
          · rename_i ℓ' Φ' M' t' hl
            cases h
            have hr := localF_sound hP hσ hR (hS _ _ ht) hl
            have e₁ : FState.den { S with Φ := Φ', M := M', T := setL S.T ch.task t' } =
                { S.den with Φ := fun φ => Φ'.lookup φ, M := fun c => M'.lookup c,
                             T := setAt S.den.T ch.task (some t') } :=
              State13.eq_of rfl rfl (den_T_set S _ _) rfl rfl
            rw [e₁]
            exact .local ht hd' hr
          · obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
            rcases Option.or_eq_some_iff.mp he with he | ⟨_, he⟩
            · exact errorF_sound ht hd' (raisesF_sound hσ.lt hR he) h
            · exact errorF_sound ht hd' (bulkErrF_sound hP hσ (hS _ _ ht) he) h
  · cases h

theorem ruleF_sound (hP : P.Ok) (hσ : σ.Ok P Δ) (hS : ∀ i t, S.den.T i = some t → TaskOk P Δ t) {ch : Choice} {ℓ : Label13}
    {S' : FState} (h : ruleF P σ S ch = some (ℓ, S')) : Rule13 P S.den ℓ ch.task S'.den := by
  unfold ruleF at h
  split at h <;> exact ruleAt_sound hP hσ hS h

/-- **What `stepF` computes is a step of §3.3.** -/
theorem stepF_sound (hP : P.Ok) (hσ : σ.Ok P Δ) (hS : ∀ i t, S.den.T i = some t → TaskOk P Δ t) {ch : Choice} {ℓ : Label13}
    {S' : FState} (h : stepF P σ S ch = some (ℓ, S')) : Step13 P S.den ℓ (some S'.den) := by
  unfold stepF at h
  split at h
  · rename_i ℓ₁ S₁ hr
    obtain ⟨S₂, hs, e⟩ := of_map h
    cases e
    exact .task ⟨S₁.den, ruleF_sound hP hσ hS hr, FState.settleF_den hs⟩
  · cases h

end Sound

end StreamLog
