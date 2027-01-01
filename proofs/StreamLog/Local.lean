/-
StreamLog v0.13.14, §3.3: **the step that a task takes by itself, as a function that computes**.

`localF` computes, for the rules that rewrite one task (`LStep13`), the label, the futures, the channels and the task after the
step. It looks at every condition of the rule itself. Bulk queries are left out (§3.6): their answers need a certificate that none is
missing. What the function gives is a step by the rules (`localF_sound`).

Three things come from outside, and the theorem says what they have to be: what is known of the traversals of lower levels (`Knows`),
whether a value may come in from the environment (`okIn`), and that the calls of the task stand at instances, which every well-typed
state has.
-/
import StreamLog.Aside
import StreamLog.Walk
import StreamLog.Table
import StreamLog.ProcVariants

namespace StreamLog

/-! ### Positions of a channel -/

/-- The channel whose name or end is `k`. -/
def FState.baseF (S : FState) (k : Name) : Option (Name × MBox) :=
  match S.M.lookup k with
  | some mb => some (k, mb)
  | none =>
    ((S.M.map Prod.fst).filterMap (fun c =>
      match S.M.lookup c with
      | some mb => match mb.ends with
        | some (cp, cm) => if k = cp ∨ k = cm then some (c, mb) else none
        | none => none
      | none => none)).head?

theorem FState.baseF_sound {S : FState} {k c : Name} {mb : MBox} (h : S.baseF k = some (c, mb)) :
    S.den.M c = some mb ∧ mb.Base c k := by
  unfold FState.baseF at h
  split at h
  · rename_i mb' hmb
    cases h
    exact ⟨hmb, .inl rfl⟩
  · have hm := List.mem_of_head? h
    obtain ⟨c', _, hc⟩ := List.mem_filterMap.mp hm
    split at hc
    · rename_i mb' hmb
      split at hc
      · rename_i cp cm he
        split at hc
        · rename_i hk
          cases hc
          exact ⟨hmb, .inr ⟨cp, cm, he, hk⟩⟩
        · cases hc
      · cases hc
    · cases hc

/-- `k` is a position that a send may use. -/
def sendPosB (c k : Name) (mb : MBox) : Bool :=
  decide (k = c) || (match mb.ends with | some (cp, _) => decide (k = cp) | none => false)

theorem sendPosB_sound {c k : Name} {mb : MBox} (h : sendPosB c k mb = true) : mb.SendPos c k := by
  unfold sendPosB at h
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h
  · split at h
    · rename_i cp cm he
      rw [decide_eq_true_eq] at h
      subst h
      exact .inr ⟨cm, he⟩
    · cases h

/-- `k` is a position that a receive may use. -/
def recvPosB (c k : Name) (mb : MBox) : Bool :=
  decide (k = c) || (match mb.ends with | some (_, cm) => decide (k = cm) | none => false)

theorem recvPosB_sound {c k : Name} {mb : MBox} (h : recvPosB c k mb = true) : mb.RecvPos c k := by
  unfold recvPosB at h
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h
  · split at h
    · rename_i cp cm he
      rw [decide_eq_true_eq] at h
      subst h
      exact .inr ⟨cp, he⟩
    · cases h

/-- The futures of a list of concrete capabilities. -/
def futs : List Cap → Option (List Name)
  | [] => some []
  | .fut φ :: ws => (futs ws).map (φ :: ·)
  | .pvar _ :: _ => none

theorem futs_sound : ∀ {ws : List Cap} {φs : List Name}, futs ws = some φs → ws = φs.map Cap.fut
  | [], _, h => by cases h; rfl
  | .fut φ :: ws, φs, h => by
    obtain ⟨l, hl, rfl⟩ := of_map h
    rw [futs_sound hl]
    rfl
  | .pvar _ :: _, _, h => by cases h

/-! ### New names for a procedure -/

/-- Exchanges each name of the list with a new one, `k` and the numbers after it, if neither is in `Ext`. -/
def freshen (ext : NCtx) : List Name → Nat → Option Ren
  | [], _ => some Ren.id
  | a :: as, k =>
    if (ext a).isNone && (ext k).isNone then (freshen ext as (k + 1)).map (Ren.swap a k).comp else none

theorem ren_swap_fix {ext : NCtx} {a b : Name} (ha : ext a = none) (hb : ext b = none) :
    ext.ren (Ren.swap a b) = ext := by
  funext n
  show ext ((Ren.swap a b).g n) = ext n
  show ext (if n = a then b else if n = b then a else n) = ext n
  split
  · rename_i e; rw [e, ha, hb]
  · split
    · rename_i e; rw [e, ha, hb]
    · rfl

theorem freshen_fix {ext : NCtx} : ∀ {as : List Name} {k : Nat} {ν : Ren}, freshen ext as k = some ν →
    ext.ren ν = ext
  | [], _, _, h => by cases h; rfl
  | a :: as, k, ν, h => by
    unfold freshen at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨ν', hν, rfl⟩ := of_map h
      have ih := freshen_fix hν
      have hs := ren_swap_fix hc.1 hc.2
      funext n
      have h₁ : ext (ν'.g n) = ext n := congrFun ih n
      have h₂ : ext ((Ren.swap a k).g (ν'.g n)) = ext (ν'.g n) := congrFun hs (ν'.g n)
      exact h₂.trans h₁
    · cases h

/-- The clause of `q` with new variables and names, for a call in the process `Q₀`; the names from `k` on. -/
def procF (P : Program) (q : Ref) (Q₀ : Proc) (k : Nat) : Option (List Var × Proc) :=
  match P.D.procClause q.sym with
  | some (ys₀, B₀) =>
    let n := above (ys₀ ++ B₀.vars)
    let ρ := Ren.shift n (max n (above Q₀.vars)) (Nat.le_max_left _ _)
    (freshen P.D.ext B₀.bn k).map (fun ν => (ys₀.map ρ.f, (B₀.ren ρ ν).tsubst q.inst))
  | none => none

theorem procF_sound {P : Program} {q : Ref} {Q₀ : Proc} {k : Nat} {ys : List Var} {B : Proc}
    (h : procF P q Q₀ k = some (ys, B)) (hi : InstSubst P.D q.inst) (hm : q.inst.NoMsg) :
    procVariants P.D q ys B := by
  unfold procF at h
  split at h
  · rename_i ys₀ B₀ hc
    obtain ⟨ν, hν, e⟩ := of_map h
    cases e
    exact ⟨hi, hm, ys₀, B₀, hc, _, ν, freshen_fix hν, rfl, rfl⟩
  · cases h

/-! ### The rules -/

/-- What a step leaves: the label, the futures, the channels and the task. -/
abbrev Out := Label13 × List (Name × FutVal) × List (Name × MBox) × Task

/-- The step is one of the rules for a single task. -/
def Right (P : Program) (S : FState) (i : Ident) (t : Task) (o : Out) : Prop :=
  LStep13 P S.den (Others13 S.den i) t o.1 (fun φ => o.2.1.lookup φ) (fun c => o.2.2.1.lookup c) o.2.2.2

section Rules

variable (P : Program) (S : FState) (R : List Name) (i : Ident)

/-- R-SEND, R-SEND-BLK and R-OUT, for `Q₀ = k⟨t ; w̄⟩ . Q`. -/
def sendF (Q₀ : Proc) (k t : Term) (ws : List Cap) (Q : Proc) : Option Out :=
  match k with
  | .name k =>
    match S.baseF k with
    | some (c, mb) =>
      if mb.q.length < mb.κ then
        if sendPosB c k mb ∧ S.plainF c = false ∧ t.vars = [] then
          (futs ws).map (fun φs => (.tau, S.Φ, setL S.M c { mb with q := mb.q ++ [⟨t, φs⟩] }, ⟨Q, .run⟩))
        else none
      else if mb.q.length = mb.κ ∧ S.abandonedF R c = false then some (.tau, S.Φ, S.M, ⟨Q₀, .blk c⟩)
      else none
    | none =>
      if (P.D.ext k).isSome ∧ ws = [] ∧ t.vars = [] then some (.out k t, S.Φ, S.M, ⟨Q, .run⟩) else none
  | _ => none

/-- R-RECV, R-RECV-EMPTY and R-IN, for `Q₀ = k(x ; ȳ) . Q`, with the value that the environment gives. -/
def recvF (okIn : Name → Term → Bool) (v? : Option Term) (Q₀ : Proc) (k : Term) (x : Var) (ys : List Var)
    (Q : Proc) : Option Out :=
  match k with
  | .name k =>
    match S.baseF k with
    | some (c, mb) =>
      match mb.q with
      | m :: q =>
        if recvPosB c k mb then some (.tau, S.Φ, setL S.M c { mb with q := q }, ⟨recvCont x ys m Q, .run⟩)
        else none
      | [] => if S.closedF R c = false then some (.tau, S.Φ, S.M, ⟨Q₀, .waitc c⟩) else none
    | none =>
      match v?, ys with
      | some v, [] => if okIn k v then some (.inp k v, S.Φ, S.M, ⟨Q.subst (Subst.single x v), .run⟩) else none
      | _, _ => none
  | _ => none

/-- R-ON-RECV, R-ON-EMPTY, R-ON-END and R-ON-IN. -/
def onF (okIn : Name → Term → Bool) (v? : Option Term) (k : Term) (x : Var) (ys : List Var)
    (Q₁ Q₂ : Proc) : Option Out :=
  match k with
  | .name k =>
    match S.baseF k with
    | some (c, mb) =>
      match mb.q with
      | m :: q =>
        if recvPosB c k mb then some (.tau, S.Φ, setL S.M c { mb with q := q }, ⟨recvCont x ys m Q₁, .run⟩)
        else none
      | [] =>
        if S.closedF R c = false then some (.tau, S.Φ, S.M, ⟨.on (.name k) x ys Q₁ Q₂, .waitc c⟩)
        else if mb.mark.isNone then some (.tau, S.Φ, S.M, ⟨Q₂, .run⟩) else none
    | none =>
      match v?, ys with
      | some v, [] => if okIn k v then some (.inp k v, S.Φ, S.M, ⟨Q₁.subst (Subst.single x v), .run⟩) else none
      | _, _ => none
  | _ => none

/-- R-PROC, with names from `n` on. -/
def callF (q : Ref) (es : List Actual) (Q : Proc) (n : Nat) : Option Out :=
  match procF P q (.act (.call q es) Q) n with
  | some (ys, B) =>
    if (ys ++ B.vars).all (fun z => decide (z ∉ (Proc.act (.call q es) Q).vars)) ∧
        B.bn.all (fun c => S.unallocF P c && decide (c ∉ Q.bn)) then
      some (.tau, S.Φ, S.M, ⟨expand ys B es Q, .run⟩)
    else none
  | none => none

/-- The rules for a task in status `run`. -/
def runF (okIn : Name → Term → Bool) (v? : Option Term) (n : Nat) : Proc → Option Out
  | .newc c _ κ Q =>
    if S.unallocF P c ∧ c ∉ S.othersF i then some (.tau, S.Φ, setL S.M c ⟨[], κ, none, none⟩, ⟨Q, .run⟩) else none
  | .newce c cp cm _ κ Q =>
    if (S.unallocF P c ∧ S.unallocF P cp ∧ S.unallocF P cm) ∧ (c ≠ cp ∧ c ≠ cm ∧ cp ≠ cm) ∧
        (c ∉ S.othersF i ∧ cp ∉ S.othersF i ∧ cm ∉ S.othersF i) then
      some (.tau, S.Φ, setL S.M c ⟨[], κ, none, some (cp, cm)⟩, ⟨Q, .run⟩)
    else none
  | .newf φ _ Q =>
    if S.unallocF P φ ∧ φ ∉ S.othersF i then some (.tau, setL S.Φ φ .unbound, S.M, ⟨Q, .run⟩) else none
  | .ex x _ Q => some (.tau, S.Φ, S.M, ⟨Q.subst (Subst.single x (.var (above (x :: Q.vars)))), .run⟩)
  | .act (.unify a b) Q => (unify [a] [b]).map (fun θ => (.tau, S.Φ, S.M, ⟨Q.subst θ, .run⟩))
  | .act (.send k t) Q => sendF P S R (.act (.send k t) Q) k t [] Q
  | .act (.sendc k t ws) Q => sendF P S R (.act (.sendc k t ws) Q) k t ws Q
  | .act (.recv k x) Q => recvF S R okIn v? (.act (.recv k x) Q) k x [] Q
  | .recvc k x ys Q => recvF S R okIn v? (.recvc k x ys Q) k x ys Q
  | .on k x ys Q₁ Q₂ => onF S R okIn v? k x ys Q₁ Q₂
  | .act (.bind (.fut φ) t) Q =>
    match S.Φ.lookup φ with
    | some .unbound => if t.vars = [] then some (.tau, setL S.Φ φ (.val t), S.M, ⟨Q, .run⟩) else none
    | _ => none
  | .act (.wait (.name φ) x) Q =>
    match S.Φ.lookup φ with
    | some (.val v) => some (.tau, S.Φ, S.M, ⟨Q.subst (Subst.single x v), .run⟩)
    | some .unbound => some (.tau, S.Φ, S.M, ⟨.act (.wait (.name φ) x) Q, .waitf φ⟩)
    | _ => none
  | .act (.call q es) Q => callF P S q es Q n
  | .act (.once p ū) Q => some (.tau, S.Φ, S.M, ⟨.act (.once p ū) Q, .srch [rootBranch p ū] []⟩)
  | .ite p ū Q₁ Q₂ => some (.tau, S.Φ, S.M, ⟨.ite p ū Q₁ Q₂, .srch [rootBranch p ū] []⟩)
  | .act (.all .dfs d t p ū) Q =>
    some (.tau, S.Φ, S.M, ⟨.act (.all .dfs d t p ū) Q, .srch [rootBranch p ū] []⟩)
  | _ => none

/-- (R-WAKE) of a task whose group has no mark. -/
def wakeF (Q : Proc) : Status → Option Out
  | .waitf φ =>
    match S.Φ.lookup φ with
    | some .unbound => none
    | some _ => some (.tau, S.Φ, S.M, ⟨Q, .run⟩)
    | none => none
  | .waitc c =>
    match S.M.lookup c with
    | some mb => if mb.q.length ≠ 0 ∨ S.closedF R c = true then some (.tau, S.Φ, S.M, ⟨Q, .run⟩) else none
    | none => none
  | .blk c =>
    match S.M.lookup c with
    | some mb => if mb.q.length < mb.κ ∨ S.abandonedF R c = true then some (.tau, S.Φ, S.M, ⟨Q, .run⟩) else none
    | none => none
  | _ => none

/-- The query of a process that searches. -/
def queryOf : Proc → Option (PredSym × List Term × Option Term)
  | .act (.once p ū) _ => some (p, ū, none)
  | .ite p ū _ _ => some (p, ū, none)
  | .act (.all .dfs _ t p ū) _ => some (p, ū, some t)
  | _ => none

/-- R-SEARCH and what follows a search. -/
def searchF (rank : Sym → Nat) (cls : Sym → List (List Var × Goal)) (neg : PredSym → List Term → Option NegOutcome)
    (col : PredSym → List Term → Nat → Option AggOutcome) (H : Proc) (Ξ : Stack) (A : List Term) : Option Out :=
  match queryOf H with
  | some (_, ū, _) =>
    match next P cls neg col Ξ with
    | .step Ξ' => some (.tau, S.Φ, S.M, ⟨H, .srch Ξ' A⟩)
    | .answer r Ξ' =>
      match unify ū r, H with
      | some θ, .act (.once _ _) Q => some (.tau, S.Φ, S.M, ⟨Q.subst θ, .run⟩)
      | some θ, .ite _ _ Q₁ _ => some (.tau, S.Φ, S.M, ⟨Q₁.subst θ, .run⟩)
      | some θ, .act (.all .dfs _ t _ _) _ => some (.tau, S.Φ, S.M, ⟨H, .srch Ξ' (A ++ [t.subst θ])⟩)
      | _, _ => none
    | .empty =>
      match H with
      | .ite _ _ _ Q₂ => some (.tau, S.Φ, S.M, ⟨Q₂, .run⟩)
      | .act (.all .dfs d _ _ _) Q =>
        match setOf rank A with
        | some ws => (unify [d] [.setv ws]).map (fun θ => (.tau, S.Φ, S.M, ⟨Q.subst θ, .run⟩))
        | none => none
      | _ => none
    | _ => none
  | none => none

end Rules

section Sound

variable {P : Program} {S : FState} {R : List Name} {i : Ident}

theorem not_closed (hR : S.reachF = some R) {c : Name} (h : S.closedF R c = false) : ¬ Closed S.den c :=
  fun hc => by rw [(FState.closedF_iff hR c).mpr hc] at h; cases h

theorem not_abandoned (hR : S.reachF = some R) {c : Name} (h : S.abandonedF R c = false) :
    ¬ Abandoned S.den c := fun hc => by rw [(FState.abandonedF_iff hR c).mpr hc] at h; cases h

theorem not_plain {c : Name} (h : S.plainF c = false) : ¬ PlainlyAbandoned S.den c :=
  fun hc => by rw [(FState.plainF_iff S c).mpr hc] at h; cases h

theorem sendF_sound (hR : S.reachF = some R) {Q₀ Q : Proc} {k t : Term} {ws : List Cap} {o : Out}
    (hview : Q₀.sendView = some (k, t, ws, Q)) (h : sendF P S R Q₀ k t ws Q = some o) :
    Right P S i ⟨Q₀, .run⟩ o := by
  unfold sendF at h
  split at h
  · rename_i k
    split at h
    · rename_i c mb hb
      obtain ⟨hm, hbase⟩ := FState.baseF_sound hb
      split at h
      · rename_i hroom
        split at h
        · rename_i hc
          obtain ⟨φs, hφ, rfl⟩ := of_map h
          unfold Right
          dsimp only
          rw [lookup_setL]
          exact .send hview hm (sendPosB_sound hc.1) hroom (not_plain hc.2.1) hc.2.2 (futs_sound hφ)
        · cases h
      · split at h
        · rename_i hc
          cases h
          exact .sendBlk hview hm hbase hc.1 (not_abandoned hR hc.2)
        · cases h
    · split at h
      · rename_i hc
        cases h
        obtain ⟨hx, rfl, ht⟩ := hc
        exact .out hview (fun e => by rw [e] at hx; cases hx) ht
      · cases h
  · cases h

/-- What the environment may give: a value of the channel's type without names. -/
def InOk (P : Program) (okIn : Name → Term → Bool) : Prop :=
  ∀ c v, okIn c v = true → ∃ τ, P.D.ext c = some (.ch τ) ∧ HasTy P.D NCtx.empty Ctx.empty v τ

theorem recvF_sound (hR : S.reachF = some R) {okIn : Name → Term → Bool} (hin : InOk P okIn) {v? : Option Term}
    {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var} {o : Out}
    (hview : Q₀.recvView = some (k, x, ys, Q)) (h : recvF S R okIn v? Q₀ k x ys Q = some o) :
    Right P S i ⟨Q₀, .run⟩ o := by
  unfold recvF at h
  split at h
  · rename_i k
    split at h
    · rename_i c mb hb
      obtain ⟨hm, hbase⟩ := FState.baseF_sound hb
      split at h
      · rename_i m q hq
        split at h
        · rename_i hc
          cases h
          unfold Right
          dsimp only
          rw [lookup_setL]
          exact .recv hview hm (recvPosB_sound hc) hq
        · cases h
      · rename_i hq
        split at h
        · rename_i hc
          cases h
          exact .recvEmpty hview hm hbase hq (not_closed hR hc)
        · cases h
    · split at h
      · split at h
        · rename_i hc
          cases h
          obtain ⟨τ, h₁, h₂⟩ := hin _ _ hc
          exact .inp hview h₁ h₂
        · cases h
      · cases h
  · cases h

theorem onF_sound (hR : S.reachF = some R) {okIn : Name → Term → Bool} (hin : InOk P okIn) {v? : Option Term}
    {Q₁ Q₂ : Proc} {k : Term} {x : Var} {ys : List Var} {o : Out}
    (h : onF S R okIn v? k x ys Q₁ Q₂ = some o) : Right P S i ⟨.on k x ys Q₁ Q₂, .run⟩ o := by
  unfold onF at h
  split at h
  · rename_i k
    split at h
    · rename_i c mb hb
      obtain ⟨hm, hbase⟩ := FState.baseF_sound hb
      split at h
      · rename_i m q hq
        split at h
        · rename_i hc
          cases h
          unfold Right
          dsimp only
          rw [lookup_setL]
          exact .onRecv hm (recvPosB_sound hc) hq
        · cases h
      · rename_i hq
        split at h
        · rename_i hc
          cases h
          exact .onEmpty hm hbase hq (not_closed hR hc)
        · rename_i hc
          split at h
          · rename_i hmark
            cases h
            exact .onEnd hm hbase hq ((FState.closedF_iff hR c).mp (by simpa using hc))
              (Option.isNone_iff_eq_none.mp hmark)
          · cases h
    · split at h
      · split at h
        · rename_i hc
          cases h
          obtain ⟨τ, h₁, h₂⟩ := hin _ _ hc
          exact .onIn h₁ h₂
        · cases h
      · cases h
  · cases h

theorem callF_sound (hpv : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B) {q : Ref} {es : List Actual}
    {Q : Proc} {n : Nat} {o : Out} (hi : InstSubst P.D q.inst) (hm : q.inst.NoMsg)
    (h : callF P S q es Q n = some o) : Right P S i ⟨.act (.call q es) Q, .run⟩ o := by
  unfold callF at h
  split at h
  · rename_i ys B hB
    split at h
    · rename_i hc
      cases h
      have h₁ := List.all_eq_true.mp hc.1
      have h₂ := List.all_eq_true.mp hc.2
      refine .proc ((hpv q ys B).mpr (procF_sound hB hi hm)) (fun z hz => by simpa using h₁ z hz) (fun c hc' => ?_)
      have := h₂ c hc'
      rw [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨FState.unallocF_sound this.1, this.2⟩
    · cases h
  · cases h

/-- The calls at the head of the process stand at instances. Every typed process has that. -/
def CallOk (P : Program) (Q₀ : Proc) : Prop :=
  ∀ q es Q, Q₀ = .act (.call q es) Q → InstSubst P.D q.inst ∧ q.inst.NoMsg

/-- **What `runF` computes is a step by the rules.** -/
theorem runF_sound (hR : S.reachF = some R) (hpv : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B)
    {okIn : Name → Term → Bool} (hin : InOk P okIn) {v? : Option Term} {n : Nat} {Q₀ : Proc} {o : Out}
    (hcall : CallOk P Q₀) (h : runF P S R i okIn v? n Q₀ = some o) : Right P S i ⟨Q₀, .run⟩ o := by
  have hoth : ∀ {c : Name}, c ∉ S.othersF i → ¬ Others13 S.den i c :=
    fun hc hx => hc ((FState.othersF_iff S i _).mpr hx)
  unfold runF at h
  split at h
  · -- R-NEWC
    split at h
    · rename_i hc
      cases h
      unfold Right
      dsimp only
      rw [lookup_setL]
      exact .newc (FState.unallocF_sound hc.1) (hoth hc.2)
    · cases h
  · -- R-NEWC with ends
    split at h
    · rename_i hc
      cases h
      obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩, h₇, h₈, h₉⟩ := hc
      unfold Right
      dsimp only
      rw [lookup_setL]
      exact .newce (FState.unallocF_sound h₁) (FState.unallocF_sound h₂) (FState.unallocF_sound h₃) h₄ h₅ h₆
        (hoth h₇) (hoth h₈) (hoth h₉)
    · cases h
  · -- R-NEWF
    split at h
    · rename_i hc
      cases h
      unfold Right
      dsimp only
      rw [lookup_setL]
      exact .newf (FState.unallocF_sound hc.1) (hoth hc.2)
    · cases h
  · -- R-EXISTS
    rename_i x _ Q
    cases h
    have ha := above_not_mem (x :: Q.vars)
    exact .ex (fun e => ha (by rw [e]; exact List.mem_cons_self)) (fun e => ha (List.mem_cons_of_mem _ e))
  · -- R-UNIFY
    obtain ⟨θ, hθ, rfl⟩ := of_map h
    exact .unify (unify_some hθ)
  · exact sendF_sound hR rfl h
  · exact sendF_sound hR rfl h
  · exact recvF_sound hR hin rfl h
  · exact recvF_sound hR hin rfl h
  · exact onF_sound hR hin h
  · -- R-BIND
    split at h
    · rename_i hφ
      split at h
      · rename_i ht
        cases h
        unfold Right
        dsimp only
        rw [lookup_setL]
        exact .bind hφ ht
      · cases h
    · cases h
  · -- R-WAIT-READY, R-WAIT-SUSP
    split at h
    · rename_i hφ
      cases h
      exact .waitReady hφ
    · rename_i hφ
      cases h
      exact .waitSusp hφ
    · cases h
  · obtain ⟨hi, hm⟩ := hcall _ _ _ rfl
    exact callF_sound hpv hi hm h
  · cases h; exact .query .once
  · cases h; exact .query .ite
  · cases h; exact .query .all
  · cases h

/-- **What `wakeF` computes is R-WAKE.** -/
theorem wakeF_sound (hR : S.reachF = some R) {Q : Proc} {s : Status} {o : Out} (h : wakeF S R Q s = some o) :
    Right P S i ⟨Q, s⟩ o := by
  unfold wakeF at h
  split at h
  · split at h
    · cases h
    · rename_i f hne hφ
      cases h
      exact .wakeF hφ hne
    · cases h
  · split at h
    · rename_i mb hmb
      split at h
      · rename_i hc
        cases h
        refine .wakeC hmb (hc.imp (fun hq e => hq (by rw [e]; rfl)) (FState.closedF_iff hR _).mp)
      · cases h
    · cases h
  · split at h
    · rename_i mb hmb
      split at h
      · rename_i hc
        cases h
        exact .wakeB hmb (hc.imp id (FState.abandonedF_iff hR _).mp)
      · cases h
    · cases h
  · cases h

theorem queryOf_sound {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term}
    (h : queryOf H = some (p, ū, ot)) : QForm H p ū ot := by
  unfold queryOf at h
  split at h <;> cases h
  · exact .once
  · exact .ite
  · exact .all

/-- **What `searchF` computes is R-SEARCH, or what the rules say at an answer and at the end.** -/
theorem searchF_sound {rank : Sym → Nat} {cls : Sym → List (List Var × Goal)}
    {neg : PredSym → List Term → Option NegOutcome} {col : PredSym → List Term → Nat → Option AggOutcome} {Δ : NCtx}
    (hlt : ∀ v w, P.lt v w ↔ Term.Prec rank v w)
    (hv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hk : Knows P Δ neg col) {H : Proc} {Ξ : Stack}
    {A : List Term} {o : Out} (hh : HeadOk P Δ Ξ) (h : searchF P S rank cls neg col H Ξ A = some o) :
    Right P S i ⟨H, .srch Ξ A⟩ o := by
  unfold searchF at h
  split at h
  · rename_i p ū ot hq
    split at h
    · rename_i Ξ' hn
      cases h
      exact .search (queryOf_sound hq) (next_sound hv hk hh hn)
    · rename_i r Ξ' hn
      have e := next_answer hn
      subst e
      split at h
      · rename_i θ _ _ Q hθ
        cases h
        cases hq
        exact .onceYes (unify_some hθ)
      · rename_i θ _ _ Q₁ Q₂ hθ
        cases h
        cases hq
        exact .ifYes (unify_some hθ)
      · rename_i θ d t _ _ Q hθ
        cases h
        cases hq
        exact .allAns (unify_some hθ)
      · cases h
    · rename_i hn
      have e := next_empty hn
      subst e
      split at h
      · cases h; exact .ifNo
      · split at h
        · rename_i ws hws
          obtain ⟨θ, hθ, rfl⟩ := of_map h
          obtain ⟨h₁, h₂⟩ := setOf_iff.mp hws
          exact .allDone ⟨ws, rfl, h₁.imp (hlt _ _).mpr, h₂⟩ (unify_some hθ)
        · cases h
      · cases h
    · cases h
  · cases h

end Sound

end StreamLog
