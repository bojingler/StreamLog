/-
StreamLog v0.13.2, §3.1–§3.3: the dynamics of ends, capabilities in messages and groups.

The step relations of `Dynamic.lean` are those of v0.12 and stay as they are; this file
gives the calculus of v0.13 its own relations, over the one syntax and typing that both
share (since `0.3.30`):

* **States** (`State13`): the future store as before; mailboxes whose queues hold messages
  `⟨v ; φ̄!⟩` (`Msg`), with a failure mark and, for a channel made by `(ν c c⁺ c⁻)`, the
  names of its two ends (`MBox`); the groups `𝔾` with parent, capability and mark, and the
  group of each task (`grp`).
* **Names** (`Proc.fn`, §1.7): the free names of a process; a write capability `φ!` counts
  as an occurrence of `φ`.
* **Reachable names** (`Reach`, §3.1): the least set holding the free names of every task,
  closed under the values of reachable futures and under the messages of channels whose
  name or receive end is reachable. **Closed**, **abandoned** and **plainly abandoned**
  channels are defined from it (`Closed`, `Abandoned`, `PlainlyAbandoned`).
* **Groups**: membership through the parents (`Anc`, `HasMember`), and **doomed** tasks.
* **Settling** (`settle`): groups without members end and resolve their capability;
  abandoned queues are emptied and their capabilities poisoned with `dropped`.
* **Rules** (§3.3): `LStep13` for the rules that rewrite one task, `Raises13` for "raises
  `e`", `Rule13` for the transitions of a state before settling, and `TStep13` and
  `Step13` for the steps of §4, a rule followed by settling.

Representation. A send `k⟨t⟩` of v0.12 is the send `k⟨t ; ⟩` without capabilities, and a
receive `k(x)` is `k(x ; )` (`Proc.sendView`, `Proc.recvView`), so one rule covers both
forms and every v0.12 process is a v0.13 process. A channel made by the `ν` of v0.12 has no
end names (`MBox.ends = none`); one made by `newce c cp cm` has the ends `cp` and `cm`,
names of their own, as the specification has them. `base(k) = c` is `MBox.Base`.
-/
import StreamLog.Dynamic

namespace StreamLog

/-! ### Free names (§1.7) -/

def Cap.names : Cap → List Name
  | .fut φ => [φ]
  | .pvar _ => []

def Cap.namesL : List Cap → List Name
  | [] => []
  | w :: ws => w.names ++ Cap.namesL ws

def Actual.names : Actual → List Name
  | .tm t => t.names
  | .cap w => w.names

def Actual.namesL : List Actual → List Name
  | [] => []
  | e :: es => e.names ++ Actual.namesL es

/-- The names of an action: those of its terms, and `φ` for every capability `φ!`. -/
def Action.names : Action → List Name
  | .send k t => k.names ++ t.names
  | .recv k _ => k.names
  | .unify t₁ t₂ => t₁.names ++ t₂.names
  | .bind w t => w.names ++ t.names
  | .wait k _ => k.names
  | .call _ es => Actual.namesL es
  | .spawn _ es => Actual.namesL es
  | .once _ ū => Term.namesL ū
  | .all _ d t _ ū => d.names ++ t.names ++ Term.namesL ū
  | .sendc k t ws => k.names ++ t.names ++ Cap.namesL ws
  | .group w _ es => w.names ++ Actual.namesL es

/-- `fn(P)`: the free names of `P` (§1.7). The names bound by `ν` are not free. -/
def Proc.fn : Proc → List Name
  | .nil => []
  | .act a P => a.names ++ P.fn
  | .ite _ ū P Q => Term.namesL ū ++ P.fn ++ Q.fn
  | .par P Q => P.fn ++ Q.fn
  | .newc c _ _ P => P.fn.filter (fun n => n ≠ c)
  | .newf φ _ P => P.fn.filter (fun n => n ≠ φ)
  | .ex _ _ P => P.fn
  | .recvc k _ _ P => k.names ++ P.fn
  | .on k _ _ P Q => k.names ++ P.fn ++ Q.fn
  | .newce c cp cm _ _ P => P.fn.filter (fun n => n ≠ c ∧ n ≠ cp ∧ n ≠ cm)

/-! ### §3.1 States of v0.13 -/

/-- A message `⟨v ; φ₁!,…,φₙ!⟩`: a value and the futures whose write capabilities it
carries. -/
structure Msg where
  v : Term
  caps : List Name

/-- A mailbox `M(c)`: the queue, the capacity, the failure mark `mk(c)`, and the names of
the ends `c⁺`, `c⁻` if the channel was made with them. -/
structure MBox where
  q : List Msg
  κ : Nat
  mark : Option Err
  ends : Option (Name × Name)

/-- Group names `h`: not names in the sense of terms. -/
abbrev GName := Nat

/-- `𝔾(h) = (parent, φ!, mark)`, the parent `none` for `⊤`. -/
structure GEntry where
  parent : Option GName
  cap : Name
  mark : Option Err

/-- `S = ⟨Φ, M, T⟩` with the groups `𝔾` and `grp` as a fourth component (`grp i = none` is
`⊤`). -/
structure State13 where
  Φ : FStore
  M : Name → Option MBox
  T : Tasks
  G : GName → Option GEntry
  grp : Ident → Option GName

/-- The labels of v0.13 (§3.2): those of v0.12 and `caught(e)`. -/
inductive Label13 where
  | tau
  | out (c : Name) (v : Term)
  | inp (c : Name) (v : Term)
  | err (e : Err)
  | caught (e : Err)
  | ok
  | dead

/-! ### Ends -/

/-- `n` is one of the ends of the mailbox. -/
def MBox.HasEnd (mb : MBox) (n : Name) : Prop :=
  ∃ cp cm, mb.ends = some (cp, cm) ∧ (n = cp ∨ n = cm)

/-- `base(k) = c` for the mailbox `mb` of `c`: `k` is `c`, `c⁺` or `c⁻`. -/
def MBox.Base (mb : MBox) (c k : Name) : Prop := k = c ∨ mb.HasEnd k

/-- `k` is `c` or `c⁺`: a position a send may use. -/
def MBox.SendPos (mb : MBox) (c k : Name) : Prop := k = c ∨ ∃ cm, mb.ends = some (k, cm)

/-- `k` is `c` or `c⁻`: a position a receive may use. -/
def MBox.RecvPos (mb : MBox) (c k : Name) : Prop := k = c ∨ ∃ cp, mb.ends = some (cp, k)

/-- `n` is the end of an allocated channel. -/
def State13.IsEnd (S : State13) (n : Name) : Prop :=
  ∃ c mb, S.M c = some mb ∧ mb.HasEnd n

/-- `n` is not allocated: no future, no channel, no end, not in `Ext`. -/
def Unalloc13 (P : Program) (S : State13) (n : Name) : Prop :=
  S.Φ n = none ∧ S.M n = none ∧ ¬ S.IsEnd n ∧ P.D.ext n = none

/-! ### Reachable names; closed and abandoned channels (§3.1) -/

/-- `reach(S)`: the least set of names that holds `fn(P)` of every task, the names of the
value of every reachable future, and the names of every message in the queue of a channel
whose name or receive end is reachable (those of its value and its capabilities). -/
inductive Reach (S : State13) : Name → Prop where
  | proc {i : Ident} {t : Task} {n : Name} : S.T i = some t → n ∈ t.proc.fn → Reach S n
  | fut {φ : Name} {v : Term} {n : Name} :
      Reach S φ → S.Φ φ = some (.val v) → n ∈ v.names → Reach S n
  | msgC {c : Name} {mb : MBox} {m : Msg} {n : Name} :
      Reach S c → S.M c = some mb → m ∈ mb.q → n ∈ m.v.names ++ m.caps → Reach S n
  | msgM {c cp cm : Name} {mb : MBox} {m : Msg} {n : Name} :
      Reach S cm → S.M c = some mb → mb.ends = some (cp, cm) → m ∈ mb.q →
      n ∈ m.v.names ++ m.caps → Reach S n

/-- `c` is **closed**: neither `c` nor `c⁺` is reachable. -/
def Closed (S : State13) (c : Name) : Prop :=
  ∃ mb, S.M c = some mb ∧ ¬ Reach S c ∧ ∀ cp cm, mb.ends = some (cp, cm) → ¬ Reach S cp

/-- `c` is **abandoned**: neither `c` nor `c⁻` is reachable. -/
def Abandoned (S : State13) (c : Name) : Prop :=
  ∃ mb, S.M c = some mb ∧ ¬ Reach S c ∧ ∀ cp cm, mb.ends = some (cp, cm) → ¬ Reach S cm

/-- `n` occurs in the state: in a process, a stored value or a queued message. -/
inductive Occurs (S : State13) : Name → Prop where
  | proc {i : Ident} {t : Task} {n : Name} : S.T i = some t → n ∈ t.proc.fn → Occurs S n
  | fut {φ : Name} {v : Term} {n : Name} : S.Φ φ = some (.val v) → n ∈ v.names → Occurs S n
  | msg {c : Name} {mb : MBox} {m : Msg} {n : Name} :
      S.M c = some mb → m ∈ mb.q → n ∈ m.v.names ++ m.caps → Occurs S n

/-- `c` is **plainly abandoned**: neither `c` nor `c⁻` occurs in the state at all. -/
def PlainlyAbandoned (S : State13) (c : Name) : Prop :=
  ∃ mb, S.M c = some mb ∧ ¬ Occurs S c ∧ ∀ cp cm, mb.ends = some (cp, cm) → ¬ Occurs S cm

/-! ### Groups -/

/-- `Anc S g h`: following parents from `g` reaches `h` (`g` is `h` or lies below it). -/
inductive Anc (S : State13) : GName → GName → Prop where
  | refl (g : GName) : Anc S g g
  | up {g g' h : GName} {ge : GEntry} :
      S.G g = some ge → ge.parent = some g' → Anc S g' h → Anc S g h

/-- The group `h` has a member task: a task whose group is `h` or lies below it. -/
def HasMember (S : State13) (h : GName) : Prop :=
  ∃ i t g, S.T i = some t ∧ S.grp i = some g ∧ Anc S g h

/-- Task `i` is **doomed**: its group has a mark. -/
def Doomed (S : State13) (i : Ident) : Prop :=
  ∃ g ge e, S.grp i = some g ∧ S.G g = some ge ∧ ge.mark = some e

/-- `⌜e⌝`, the value of `std::error` for an error (§1.9). -/
def Err.toTerm : Err → Term
  | .fail => .con "std::fail" []
  | .poisoned e => .con "std::poisoned" [e.toTerm]
  | .closed => .con "std::closed" []
  | .dropped => .con "std::dropped" []
  | .aborted => .con "std::aborted" []

/-- What a group that ends reports: `std::done`, or `std::failed(⌜e⌝)` for its mark. -/
def outcomeOf : Option Err → Term
  | none => .con "std::done" []
  | some e => .con "std::failed" [e.toTerm]

/-! ### Settling (§3.1) -/

open Classical in
/-- The state settled: every group without a member is removed and its capability
resolved with its outcome; the queue of every abandoned channel is emptied and the
capabilities of its messages poisoned with `dropped`. -/
noncomputable def settle (S : State13) : State13 where
  Φ := fun φ =>
    if h : ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g then
      some (.val (outcomeOf (Classical.choose (Classical.choose_spec h)).mark))
    else if ∃ c mb m, S.M c = some mb ∧ Abandoned S c ∧ m ∈ mb.q ∧ φ ∈ m.caps then
      some (.err .dropped)
    else S.Φ φ
  M := fun c => (S.M c).map (fun mb => if Abandoned S c then { mb with q := [] } else mb)
  T := S.T
  G := fun g => if HasMember S g then S.G g else none
  grp := S.grp

/-! ### §3.3 The rules -/

/-- The send forms, `k⟨t⟩` read as `k⟨t ; ⟩`: channel position, value, capabilities,
continuation. -/
def Proc.sendView : Proc → Option (Term × Term × List Cap × Proc)
  | .act (.send k t) Q => some (k, t, [], Q)
  | .act (.sendc k t ws) Q => some (k, t, ws, Q)
  | _ => none

/-- The receive forms, `k(x)` read as `k(x ; )`. -/
def Proc.recvView : Proc → Option (Term × Var × List Var × Proc)
  | .act (.recv k x) Q => some (k, x, [], Q)
  | .recvc k x ys Q => some (k, x, ys, Q)
  | _ => none

/-- `[ȳ ↦ w̄]`, a capability substitution from two lists. -/
def CapSubst.zipL : List Var → List Cap → CapSubst
  | y :: ys, w :: ws => fun z => if z = y then some w else CapSubst.zipL ys ws z
  | _, _ => fun _ => none

/-- `P[x ↦ v, ȳ ↦ φ̄!]`: the continuation of a receive of the message `m`. -/
def recvCont (x : Var) (ys : List Var) (m : Msg) (Q : Proc) : Proc :=
  (Q.subst (Subst.single x m.v)).csubst (CapSubst.zipL ys (m.caps.map Cap.fut))

/-- The rules that rewrite one task, with their effect on `Φ` and `M`. `S` is the state
before the step, read where a rule asks whether a channel is closed or abandoned; `others c`
says that `c` is a `ν`-binder of another task (as in v0.12). -/
inductive LStep13 (P : Program) (S : State13) (others : Name → Prop) :
    Task → Label13 → FStore → (Name → Option MBox) → Task → Prop where
  /-- (R-NEWC) for the `ν` of v0.12: a channel without end names -/
  | newc {c : Name} {τ : Ty} {κ : Nat} {Q : Proc} :
      Unalloc13 P S c → ¬ others c →
      LStep13 P S others ⟨.newc c τ κ Q, .run⟩ .tau S.Φ
        (setAt S.M c (some ⟨[], κ, none, none⟩)) ⟨Q, .run⟩
  /-- (R-NEWC) with the ends `c⁺`, `c⁻` -/
  | newce {c cp cm : Name} {τ : Ty} {κ : Nat} {Q : Proc} :
      Unalloc13 P S c → Unalloc13 P S cp → Unalloc13 P S cm → c ≠ cp → c ≠ cm → cp ≠ cm →
      ¬ others c → ¬ others cp → ¬ others cm →
      LStep13 P S others ⟨.newce c cp cm τ κ Q, .run⟩ .tau S.Φ
        (setAt S.M c (some ⟨[], κ, none, some (cp, cm)⟩)) ⟨Q, .run⟩
  /-- (R-NEWF) -/
  | newf {φ : Name} {τ : Ty} {Q : Proc} :
      Unalloc13 P S φ → ¬ others φ →
      LStep13 P S others ⟨.newf φ τ Q, .run⟩ .tau (setAt S.Φ φ (some .unbound)) S.M ⟨Q, .run⟩
  /-- (R-EXISTS) -/
  | ex {x : Var} {τ : Ty} {Q : Proc} {x' : Var} :
      x' ≠ x → x' ∉ Q.vars →
      LStep13 P S others ⟨.ex x τ Q, .run⟩ .tau S.Φ S.M
        ⟨Q.subst (Subst.single x (.var x')), .run⟩
  /-- (R-UNIFY) -/
  | unify {t₁ t₂ : Term} {Q : Proc} {θ : Subst} :
      IsMgu θ [t₁] [t₂] →
      LStep13 P S others ⟨.act (.unify t₁ t₂) Q, .run⟩ .tau S.Φ S.M ⟨Q.subst θ, .run⟩
  /-- (R-SEND): `k` is `c` or `c⁺`, there is room, `c` is not plainly abandoned -/
  | send {Q₀ Q : Proc} {k c : Name} {t : Term} {ws : List Cap} {φs : List Name} {mb : MBox} :
      Q₀.sendView = some (.name k, t, ws, Q) → S.M c = some mb → mb.SendPos c k →
      mb.q.length < mb.κ → ¬ PlainlyAbandoned S c → t.vars = [] → ws = φs.map Cap.fut →
      LStep13 P S others ⟨Q₀, .run⟩ .tau S.Φ
        (setAt S.M c (some { mb with q := mb.q ++ [⟨t, φs⟩] })) ⟨Q, .run⟩
  /-- (R-SEND-BLK): the queue is full, `c` is not abandoned -/
  | sendBlk {Q₀ Q : Proc} {k c : Name} {t : Term} {ws : List Cap} {mb : MBox} :
      Q₀.sendView = some (.name k, t, ws, Q) → S.M c = some mb → mb.Base c k →
      mb.q.length = mb.κ → ¬ Abandoned S c →
      LStep13 P S others ⟨Q₀, .run⟩ .tau S.Φ S.M ⟨Q₀, .blk c⟩
  /-- (R-OUT) -/
  | out {Q₀ Q : Proc} {c : Name} {t : Term} :
      Q₀.sendView = some (.name c, t, [], Q) → P.D.ext c ≠ none → t.vars = [] →
      LStep13 P S others ⟨Q₀, .run⟩ (.out c t) S.Φ S.M ⟨Q, .run⟩
  /-- (R-RECV): `k` is `c` or `c⁻`; the capabilities of the message enter the process -/
  | recv {Q₀ Q : Proc} {k c : Name} {x : Var} {ys : List Var} {mb : MBox} {m : Msg}
      {q : List Msg} :
      Q₀.recvView = some (.name k, x, ys, Q) → S.M c = some mb → mb.RecvPos c k →
      mb.q = m :: q →
      LStep13 P S others ⟨Q₀, .run⟩ .tau S.Φ (setAt S.M c (some { mb with q := q }))
        ⟨recvCont x ys m Q, .run⟩
  /-- (R-RECV-EMPTY): the queue is empty, `c` is not closed -/
  | recvEmpty {Q₀ Q : Proc} {k c : Name} {x : Var} {ys : List Var} {mb : MBox} :
      Q₀.recvView = some (.name k, x, ys, Q) → S.M c = some mb → mb.Base c k →
      mb.q = [] → ¬ Closed S c →
      LStep13 P S others ⟨Q₀, .run⟩ .tau S.Φ S.M ⟨Q₀, .waitc c⟩
  /-- (R-IN) -/
  | inp {Q₀ Q : Proc} {c : Name} {x : Var} {v : Term} {τ : Ty} :
      Q₀.recvView = some (.name c, x, [], Q) → P.D.ext c = some (.ch τ) →
      HasTy P.D NCtx.empty Ctx.empty v τ →
      LStep13 P S others ⟨Q₀, .run⟩ (.inp c v) S.Φ S.M ⟨Q.subst (Subst.single x v), .run⟩
  /-- (R-ON-RECV) -/
  | onRecv {k c : Name} {x : Var} {ys : List Var} {Q₁ Q₂ : Proc} {mb : MBox} {m : Msg}
      {q : List Msg} :
      S.M c = some mb → mb.RecvPos c k → mb.q = m :: q →
      LStep13 P S others ⟨.on (.name k) x ys Q₁ Q₂, .run⟩ .tau S.Φ
        (setAt S.M c (some { mb with q := q })) ⟨recvCont x ys m Q₁, .run⟩
  /-- (R-ON-EMPTY) -/
  | onEmpty {k c : Name} {x : Var} {ys : List Var} {Q₁ Q₂ : Proc} {mb : MBox} :
      S.M c = some mb → mb.Base c k → mb.q = [] → ¬ Closed S c →
      LStep13 P S others ⟨.on (.name k) x ys Q₁ Q₂, .run⟩ .tau S.Φ S.M
        ⟨.on (.name k) x ys Q₁ Q₂, .waitc c⟩
  /-- (R-ON-END): the end of the stream, no mark -/
  | onEnd {k c : Name} {x : Var} {ys : List Var} {Q₁ Q₂ : Proc} {mb : MBox} :
      S.M c = some mb → mb.Base c k → mb.q = [] → Closed S c → mb.mark = none →
      LStep13 P S others ⟨.on (.name k) x ys Q₁ Q₂, .run⟩ .tau S.Φ S.M ⟨Q₂, .run⟩
  /-- (R-ON-IN) -/
  | onIn {c : Name} {x : Var} {Q₁ Q₂ : Proc} {v : Term} {τ : Ty} :
      P.D.ext c = some (.ch τ) → HasTy P.D NCtx.empty Ctx.empty v τ →
      LStep13 P S others ⟨.on (.name c) x [] Q₁ Q₂, .run⟩ (.inp c v) S.Φ S.M
        ⟨Q₁.subst (Subst.single x v), .run⟩
  /-- (R-BIND) -/
  | bind {φ : Name} {t : Term} {Q : Proc} :
      S.Φ φ = some .unbound → t.vars = [] →
      LStep13 P S others ⟨.act (.bind (.fut φ) t) Q, .run⟩ .tau
        (setAt S.Φ φ (some (.val t))) S.M ⟨Q, .run⟩
  /-- (R-WAIT-READY) -/
  | waitReady {φ : Name} {x : Var} {Q : Proc} {v : Term} :
      S.Φ φ = some (.val v) →
      LStep13 P S others ⟨.act (.wait (.name φ) x) Q, .run⟩ .tau S.Φ S.M
        ⟨Q.subst (Subst.single x v), .run⟩
  /-- (R-WAIT-SUSP) -/
  | waitSusp {φ : Name} {x : Var} {Q : Proc} :
      S.Φ φ = some .unbound →
      LStep13 P S others ⟨.act (.wait (.name φ) x) Q, .run⟩ .tau S.Φ S.M
        ⟨.act (.wait (.name φ) x) Q, .waitf φ⟩
  /-- (R-WAKE), future -/
  | wakeF {Q : Proc} {φ : Name} {f : FutVal} :
      S.Φ φ = some f → f ≠ .unbound →
      LStep13 P S others ⟨Q, .waitf φ⟩ .tau S.Φ S.M ⟨Q, .run⟩
  /-- (R-WAKE), receive: a message, or a closed channel -/
  | wakeC {Q : Proc} {c : Name} {mb : MBox} :
      S.M c = some mb → (mb.q ≠ [] ∨ Closed S c) →
      LStep13 P S others ⟨Q, .waitc c⟩ .tau S.Φ S.M ⟨Q, .run⟩
  /-- (R-WAKE), send: room, or an abandoned channel -/
  | wakeB {Q : Proc} {c : Name} {mb : MBox} :
      S.M c = some mb → (mb.q.length < mb.κ ∨ Abandoned S c) →
      LStep13 P S others ⟨Q, .blk c⟩ .tau S.Φ S.M ⟨Q, .run⟩
  /-- (R-PROC) -/
  | proc {q : Ref} {es : List Actual} {Q : Proc} {ys : List Var} {B : Proc} :
      P.procVariant q ys B →
      (∀ z, z ∈ ys ++ B.vars → z ∉ (Proc.act (.call q es) Q).vars) →
      (∀ c, c ∈ B.bn → Unalloc13 P S c ∧ c ∉ Q.bn) →
      LStep13 P S others ⟨.act (.call q es) Q, .run⟩ .tau S.Φ S.M ⟨expand ys B es Q, .run⟩
  /-- (R-QUERY) -/
  | query {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term} :
      QForm H p ū ot →
      LStep13 P S others ⟨H, .run⟩ .tau S.Φ S.M ⟨H, .srch [rootBranch p ū] []⟩
  /-- (R-SEARCH) -/
  | search {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term} {Ξ Ξ' : Stack}
      {A : List Term} :
      QForm H p ū ot → SStep P Ξ Ξ' →
      LStep13 P S others ⟨H, .srch Ξ A⟩ .tau S.Φ S.M ⟨H, .srch Ξ' A⟩
  /-- (R-ONCE-YES) -/
  | onceYes {p : PredSym} {ū : List Term} {Q : Proc} {r : List Term} {Ξ : Stack}
      {A : List Term} {θ : Subst} :
      IsMgu θ ū r →
      LStep13 P S others ⟨.act (.once p ū) Q, .srch ((r, .nil) :: Ξ) A⟩ .tau S.Φ S.M
        ⟨Q.subst θ, .run⟩
  /-- (R-IF-YES) -/
  | ifYes {p : PredSym} {ū : List Term} {Q₁ Q₂ : Proc} {r : List Term} {Ξ : Stack}
      {A : List Term} {θ : Subst} :
      IsMgu θ ū r →
      LStep13 P S others ⟨.ite p ū Q₁ Q₂, .srch ((r, .nil) :: Ξ) A⟩ .tau S.Φ S.M
        ⟨Q₁.subst θ, .run⟩
  /-- (R-IF-NO) -/
  | ifNo {p : PredSym} {ū : List Term} {Q₁ Q₂ : Proc} {A : List Term} :
      LStep13 P S others ⟨.ite p ū Q₁ Q₂, .srch [] A⟩ .tau S.Φ S.M ⟨Q₂, .run⟩
  /-- (R-ALL-ANS) -/
  | allAns {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {r : List Term} {Ξ : Stack}
      {A : List Term} {η : Subst} :
      IsMgu η ū r →
      LStep13 P S others ⟨.act (.all .dfs d t p ū) Q, .srch ((r, .nil) :: Ξ) A⟩ .tau S.Φ S.M
        ⟨.act (.all .dfs d t p ū) Q, .srch Ξ (A ++ [t.subst η])⟩
  /-- (R-ALL-DONE) -/
  | allDone {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {A : List Term} {s : Term}
      {θ : Subst} :
      SetOf P (fun v => v ∈ A) s → IsMgu θ [d] [s] →
      LStep13 P S others ⟨.act (.all .dfs d t p ū) Q, .srch [] A⟩ .tau S.Φ S.M
        ⟨Q.subst θ, .run⟩
  /-- (R-GPU-ALL) and (R-TAB-ALL) -/
  | bulkAll {kd : AllKind} {d t : Term} {p : Ref} {ū : List Term} {Q : Proc} {s : Term}
      {θ : Subst} :
      kd ≠ .dfs → SetOf P (BulkAns P t p.sym ū) s → IsMgu θ [d] [s] →
      LStep13 P S others ⟨.act (.all kd d t (.user p) ū) Q, .run⟩ .tau S.Φ S.M
        ⟨Q.subst θ, .run⟩

/-- "`⟨P, s⟩` raises `e`", in a state of v0.13. -/
inductive Raises13 (P : Program) (S : State13) : Task → Err → Prop where
  /-- (R-UNIFY-FAIL) -/
  | unifyFail {t₁ t₂ : Term} {Q : Proc} :
      ¬ Unifiable [t₁] [t₂] → Raises13 P S ⟨.act (.unify t₁ t₂) Q, .run⟩ .fail
  /-- (R-WAIT-ERR) -/
  | waitErr {φ : Name} {x : Var} {Q : Proc} {e : Err} :
      S.Φ φ = some (.err e) → Raises13 P S ⟨.act (.wait (.name φ) x) Q, .run⟩ (.poisoned e)
  /-- (R-ONCE-NO) -/
  | onceNo {p : PredSym} {ū : List Term} {Q : Proc} {A : List Term} :
      Raises13 P S ⟨.act (.once p ū) Q, .srch [] A⟩ .fail
  /-- (R-ALL-FAIL) -/
  | allFail {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {A : List Term} {s : Term} :
      SetOf P (fun v => v ∈ A) s → ¬ Unifiable [d] [s] →
      Raises13 P S ⟨.act (.all .dfs d t p ū) Q, .srch [] A⟩ .fail
  /-- (R-GPU-FAIL) and (R-TAB-FAIL) -/
  | bulkFail {kd : AllKind} {d t : Term} {p : Ref} {ū : List Term} {Q : Proc} {s : Term} :
      kd ≠ .dfs → SetOf P (BulkAns P t p.sym ū) s → ¬ Unifiable [d] [s] →
      Raises13 P S ⟨.act (.all kd d t (.user p) ū) Q, .run⟩ .fail
  /-- (R-SEND-GONE): a send on an abandoned channel -/
  | sendGone {Q₀ Q : Proc} {k c : Name} {t : Term} {ws : List Cap} {mb : MBox} :
      Q₀.sendView = some (.name k, t, ws, Q) → S.M c = some mb → mb.Base c k →
      Abandoned S c → Raises13 P S ⟨Q₀, .run⟩ .closed
  /-- (R-RECV-END), no mark -/
  | recvEnd {Q₀ Q : Proc} {k c : Name} {x : Var} {ys : List Var} {mb : MBox} :
      Q₀.recvView = some (.name k, x, ys, Q) → S.M c = some mb → mb.Base c k →
      mb.q = [] → Closed S c → mb.mark = none → Raises13 P S ⟨Q₀, .run⟩ .closed
  /-- (R-RECV-END), marked -/
  | recvEndErr {Q₀ Q : Proc} {k c : Name} {x : Var} {ys : List Var} {mb : MBox} {e : Err} :
      Q₀.recvView = some (.name k, x, ys, Q) → S.M c = some mb → mb.Base c k →
      mb.q = [] → Closed S c → mb.mark = some e → Raises13 P S ⟨Q₀, .run⟩ (.poisoned e)
  /-- (R-ON-ERR) -/
  | onErr {k c : Name} {x : Var} {ys : List Var} {Q₁ Q₂ : Proc} {mb : MBox} {e : Err} :
      S.M c = some mb → mb.Base c k → mb.q = [] → Closed S c → mb.mark = some e →
      Raises13 P S ⟨.on (.name k) x ys Q₁ Q₂, .run⟩ (.poisoned e)

open Classical in
/-- (R-ERROR) on the mailboxes: the mark `e` on every unmarked channel whose name or send
end the failing process holds. -/
noncomputable def markM (M : Name → Option MBox) (Q : Proc) (e : Err) : Name → Option MBox :=
  fun c => (M c).map (fun mb =>
    if mb.mark = none ∧ (c ∈ Q.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ Q.fn) then
      { mb with mark := some e }
    else mb)

open Classical in
/-- (R-ERROR) on the groups: the mark `e` on the group `g` of the failing task, `aborted`
on every unmarked group below it. -/
noncomputable def markG (S : State13) (g : GName) (e : Err) : GName → Option GEntry :=
  fun h => (S.G h).map (fun ge =>
    if h = g then { ge with mark := some e }
    else if Anc S h g ∧ ge.mark = none then { ge with mark := some .aborted }
    else ge)

/-- The `ν`-binders of the other tasks. -/
def Others13 (S : State13) (i : Ident) : Name → Prop :=
  fun c => ∃ j tj, j ≠ i ∧ S.T j = some tj ∧ c ∈ tj.proc.bn

/-- `S —ℓ→ᵢ S''` before settling: the rules of §3.3 with their actor. A doomed task takes no
step but R-WAKE and R-KILL. -/
inductive Rule13 (P : Program) : State13 → Label13 → Ident → State13 → Prop where
  /-- a rule that rewrites one task keeps its identity -/
  | local {S : State13} {i : Ident} {t : Task} {ℓ : Label13} {Φ' : FStore}
      {M' : Name → Option MBox} {t' : Task} :
      S.T i = some t → ¬ Doomed S i → LStep13 P S (Others13 S i) t ℓ Φ' M' t' →
      Rule13 P S ℓ i { S with Φ := Φ', M := M', T := setAt S.T i (some t') }
  /-- (R-END) -/
  | done {S : State13} {i : Ident} :
      S.T i = some ⟨.nil, .run⟩ → ¬ Doomed S i →
      Rule13 P S .tau i { S with T := setAt S.T i none }
  /-- (R-PAR): two new identities in the group of the task -/
  | par {S : State13} {i j k : Ident} {Q₁ Q₂ : Proc} :
      S.T i = some ⟨.par Q₁ Q₂, .run⟩ → ¬ Doomed S i → S.T j = none → S.T k = none → j ≠ k →
      Rule13 P S .tau i
        { S with T := setAt (setAt (setAt S.T i none) j (some ⟨Q₁, .run⟩)) k (some ⟨Q₂, .run⟩),
                 grp := setAt (setAt S.grp j (S.grp i)) k (S.grp i) }
  /-- (R-SPAWN): the spawned task is in the group of the spawner -/
  | spawn {S : State13} {i j : Ident} {q : Ref} {es : List Actual} {Q : Proc} :
      S.T i = some ⟨.act (.spawn q es) Q, .run⟩ → ¬ Doomed S i → S.T j = none →
      Rule13 P S .tau i
        { S with T := setAt (setAt S.T i (some ⟨Q, .run⟩)) j
                   (some ⟨.act (.call q es) .nil, .run⟩),
                 grp := setAt S.grp j (S.grp i) }
  /-- (R-GROUP): the new task is the first member of a new group below the maker's -/
  | group {S : State13} {i j : Ident} {h : GName} {φ : Name} {q : Ref} {es : List Actual}
      {Q : Proc} :
      S.T i = some ⟨.act (.group (.fut φ) q es) Q, .run⟩ → ¬ Doomed S i → S.T j = none →
      S.G h = none →
      Rule13 P S .tau i
        { S with T := setAt (setAt S.T i (some ⟨Q, .run⟩)) j
                   (some ⟨.act (.call q es) .nil, .run⟩),
                 G := setAt S.G h (some ⟨S.grp i, φ, none⟩),
                 grp := setAt S.grp j (some h) }
  /-- (R-ERROR) outside a group: the label `err(e)` -/
  | error {S : State13} {i : Ident} {t : Task} {e : Err} :
      S.T i = some t → ¬ Doomed S i → Raises13 P S t e → S.grp i = none →
      Rule13 P S (.err e) i
        { S with Φ := poison S.Φ t.proc e, M := markM S.M t.proc e, T := setAt S.T i none }
  /-- (R-ERROR) in a group: the label `caught(e)`, and the marks on the groups -/
  | caught {S : State13} {i : Ident} {t : Task} {e : Err} {g : GName} :
      S.T i = some t → ¬ Doomed S i → Raises13 P S t e → S.grp i = some g →
      Rule13 P S (.caught e) i
        { S with Φ := poison S.Φ t.proc e, M := markM S.M t.proc e, T := setAt S.T i none,
                 G := markG S g e }
  /-- (R-WAKE) of a doomed task -/
  | wakeDoomed {S : State13} {i : Ident} {Q : Proc} {s : Status} :
      S.T i = some ⟨Q, s⟩ → (∃ φ, s = .waitf φ) ∨ (∃ c, s = .waitc c) ∨ (∃ c, s = .blk c) →
      Doomed S i → Rule13 P S .tau i { S with T := setAt S.T i (some ⟨Q, .run⟩) }
  /-- (R-KILL): silent, as R-ERROR for `aborted` on the futures and the channels -/
  | kill {S : State13} {i : Ident} {Q : Proc} {s : Status} :
      S.T i = some ⟨Q, s⟩ → (s = .run ∨ ∃ Ξ A, s = .srch Ξ A) → Doomed S i →
      Rule13 P S .tau i
        { S with Φ := poison S.Φ Q .aborted, M := markM S.M Q .aborted,
                 T := setAt S.T i none }

/-- A step of §4: a rule followed by settling (§3.1). -/
def TStep13 (P : Program) (S : State13) (ℓ : Label13) (i : Ident) (S' : State13) : Prop :=
  ∃ S'', Rule13 P S ℓ i S'' ∧ S' = settle S''

/-- `S —ℓ→ S'`, with `none` for the halted configuration `⊥`. -/
inductive Step13 (P : Program) : State13 → Label13 → Option State13 → Prop where
  | task {S : State13} {ℓ : Label13} {i : Ident} {S' : State13} :
      TStep13 P S ℓ i S' → Step13 P S ℓ (some S')
  /-- (R-HALT-✓) -/
  | haltOk {S : State13} : (∀ i, S.T i = none) → Step13 P S .ok none
  /-- (R-HALT-δ) -/
  | haltDead {S : State13} :
      (∃ i, S.T i ≠ none) → (¬ ∃ ℓ i S', TStep13 P S ℓ i S') → Step13 P S .dead none

end StreamLog
