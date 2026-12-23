/-
StreamLog v0.13.8, §4.1: configuration typing of the states of v0.13.

`Δ ⊢ S` of v0.13 (`WTW13`), with the promise contexts `Πᵢ` of the tasks made explicit:

* `Φ`, `M`, `T` and `𝔾` are finite; `dom Δ = dom Φ ∪ dom M ∪ ends ∪ Ext` (an end counting as
  allocated with its channel), `dom M ∩ Ext = ∅`, and `Δ` agrees with `Δ₀` on `Ext`;
* `Δ ⊢ Φ` as before; `Δ ⊢ M`: every mailbox has a channel type `ch(τ ; prom(σ̄))`, its ends
  the types `snd` and `rcv` of the same message type, a queue within its capacity, and
  messages `⟨v ; φ̄!⟩` with `v` a value of `τ`, pairwise distinct `φᵢ` of type `fut(σᵢ)`;
* `Δ ⊢ 𝔾`: following parents from a group reaches `⊤`; every group has a member; its
  capability has the type `prom(std::outcome)`; the group of a task is a group or `⊤`;
  every group below a marked group is marked;
* every abandoned channel has an empty queue (since v0.13.8, erratum E8). With "every group has
  a member" this says that the state is *settled* (§3.1, `State13.Settled`);
* every task is typed (`TaskTyped13`: its process under an all-`ᵘ` context, status coherence
  with the receive and send forms of v0.13, the search invariant of v0.12);
* **the ownership invariant with three kinds of owner**: every unbound future has exactly
  one owner, a task (`Πᵢ` at its payload type), a message in a queue (one of its
  capabilities), or a group (its capability); and every owned capability is an unbound
  future.

`WTW13U` is all of it but the two conditions of a settled state: it holds of the state that a
rule gives before settling.

Closedness of types (E1, `WTC`) is not part of `WTW13`; it follows as for v0.12 (`Closed`).
-/
import StreamLog.Lemma11
import StreamLog.Preservation

namespace StreamLog

/-- `std::outcome`, the type of what a group reports. -/
abbrev outcomeTy : Ty := Ty.outcome

/-- Following parents from `h` reaches `⊤`. -/
inductive ReachTop (S : State13) : GName → Prop where
  | top {h : GName} {ge : GEntry} : S.G h = some ge → ge.parent = none → ReachTop S h
  | up {h g : GName} {ge : GEntry} : S.G h = some ge → ge.parent = some g → ReachTop S g →
      ReachTop S h

/-- *Status coherence* of v0.13: a task waiting on or blocked at a channel stands at a
receive or a send on one of its names. -/
def StatusCoh13 (S : State13) (Q : Proc) : Status → Prop
  | .run => True
  | .srch _ _ => ∃ p ū ot, QForm Q p ū ot
  | .waitf φ => ∃ x Q', Q = .act (.wait (.name φ) x) Q'
  | .waitc c => ∃ mb, S.M c = some mb ∧
      ((∃ k x ys Q', Q.recvView = some (.name k, x, ys, Q') ∧ mb.Base c k) ∨
       (∃ k x ys Q₁ Q₂, Q = .on (.name k) x ys Q₁ Q₂ ∧ mb.Base c k))
  | .blk c => ∃ mb, S.M c = some mb ∧
      ∃ k t ws Q', Q.sendView = some (.name k, t, ws, Q') ∧ mb.Base c k

/-- A task of v0.13 is typed under `Δ` with promise context `Π`. -/
structure TaskTyped13 (P : Program) (Δ : NCtx) (S : State13) (Pi : PCtx) (t : Task) : Prop where
  proc : ∃ Γ : Ctx, Γ.AllU ∧ Typed P.D VSet.empty Γ Δ Pi t.proc
  coh : StatusCoh13 S t.proc t.st
  inv : ∀ Ξ A, t.st = .srch Ξ A → SearchInv P t.proc Ξ A

/-- `Δ ⊢ M` for one mailbox: its channel type, its ends, its queue. -/
def MBoxTyped (P : Program) (Δ : NCtx) (c : Name) (mb : MBox) : Prop :=
  ∃ τ σs, Δ c = some (.ch (τ.msgOf σs)) ∧ mb.q.length ≤ mb.κ ∧
    (∀ cp cm, mb.ends = some (cp, cm) →
      Δ cp = some (.snd (τ.msgOf σs)) ∧ Δ cm = some (.rcv (τ.msgOf σs))) ∧
    ∀ m, m ∈ mb.q → HasTy P.D Δ Ctx.empty m.v τ ∧ m.caps.Nodup ∧
      m.caps.length = σs.length ∧ ∀ φ σ, (φ, σ) ∈ m.caps.zip σs → Δ φ = some (.fut σ)

/-- `φ!` is a capability of a message in a queue. -/
def MsgOwns (S : State13) (φ : Name) : Prop :=
  ∃ c mb m, S.M c = some mb ∧ m ∈ mb.q ∧ φ ∈ m.caps

/-- `φ!` is the capability of a group. -/
def GrpOwns (S : State13) (φ : Name) : Prop :=
  ∃ h ge, S.G h = some ge ∧ ge.cap = φ

/-- `Δ ⊢ S` with the promise contexts `Πᵢ` explicit, except that the state need not be settled:
a group may be without members, and an abandoned channel may have messages. This is the state
that a rule gives, before settling. -/
structure WTW13U (P : Program) (Δ : NCtx) (S : State13) (Pis : Ident → PCtx) : Prop where
  finΦ : ∃ l : List Name, ∀ n, S.Φ n ≠ none → n ∈ l
  finM : ∃ l : List Name, ∀ n, S.M n ≠ none → n ∈ l
  finT : ∃ l : List Ident, ∀ i, S.T i ≠ none → i ∈ l
  finG : ∃ l : List GName, ∀ h, S.G h ≠ none → h ∈ l
  /-- `dom Δ = dom Φ ∪ dom M ∪ ends ∪ Ext` -/
  dom : ∀ n, Δ n ≠ none ↔ (S.Φ n ≠ none ∨ S.M n ≠ none ∨ S.IsEnd n ∨ P.D.ext n ≠ none)
  /-- `dom M ∩ Ext = ∅` -/
  disj : ∀ n, S.M n ≠ none → P.D.ext n = none
  agree : ∀ n σ, P.D.ext n = some σ → Δ n = some σ
  /-- `Δ ⊢ Φ` -/
  store : ∀ φ f, S.Φ φ = some f →
    ∃ τ, Δ φ = some (.fut τ) ∧ ∀ v, f = .val v → HasTy P.D Δ Ctx.empty v τ
  /-- `Δ ⊢ M` -/
  mbox : ∀ c mb, S.M c = some mb → MBoxTyped P Δ c mb
  /-- `Δ ⊢ 𝔾` -/
  grpTop : ∀ h ge, S.G h = some ge → ReachTop S h
  grpCap : ∀ h ge, S.G h = some ge → Δ ge.cap = some (.fut outcomeTy)
  grpOfTask : ∀ i t g, S.T i = some t → S.grp i = some g → S.G g ≠ none
  grpMarked : ∀ h g ge ge', Anc S h g → S.G g = some ge → ge.mark ≠ none →
    S.G h = some ge' → ge'.mark ≠ none
  /-- every task is typed -/
  tasks : ∀ i t, S.T i = some t → TaskTyped13 P Δ S (Pis i) t
  empty : ∀ i, S.T i = none → ∀ w, Pis i w = none
  /-- the owners hold futures only, unbound ones, at their payload types -/
  pvar : ∀ i y, Pis i (.pvar y) = none
  taskOwn : ∀ i φ τ, Pis i (.fut φ) = some τ → S.Φ φ = some .unbound ∧ Δ φ = some (.fut τ)
  msgOwn : ∀ φ, MsgOwns S φ → S.Φ φ = some .unbound
  grpOwn : ∀ φ, GrpOwns S φ → S.Φ φ = some .unbound
  /-- every unbound future has an owner -/
  owned : ∀ φ, S.Φ φ = some .unbound → (∃ i, Pis i (.fut φ) ≠ none) ∨ MsgOwns S φ ∨ GrpOwns S φ
  /-- and only one -/
  tt : ∀ i j w, i ≠ j → Pis i w ≠ none → Pis j w = none
  tm : ∀ i φ, Pis i (.fut φ) ≠ none → ¬ MsgOwns S φ
  tg : ∀ i φ, Pis i (.fut φ) ≠ none → ¬ GrpOwns S φ
  mg : ∀ φ, MsgOwns S φ → ¬ GrpOwns S φ
  mm : ∀ c₁ c₂ mb₁ mb₂ (k₁ k₂ : Nat) m₁ m₂ φ, S.M c₁ = some mb₁ → mb₁.q[k₁]? = some m₁ →
    φ ∈ m₁.caps → S.M c₂ = some mb₂ → mb₂.q[k₂]? = some m₂ → φ ∈ m₂.caps →
    c₁ = c₂ ∧ k₁ = k₂
  gg : ∀ h₁ h₂ ge₁ ge₂, S.G h₁ = some ge₁ → S.G h₂ = some ge₂ → ge₁.cap = ge₂.cap → h₁ = h₂

/-- `S` is **settled** (§3.1): no group is without members, and every abandoned channel has an
empty queue. -/
structure State13.Settled (S : State13) : Prop where
  /-- every group has a member task -/
  grpMember : ∀ h ge, S.G h = some ge → HasMember S h
  /-- every abandoned channel has an empty queue -/
  drained : ∀ c mb, S.M c = some mb → Abandoned S c → mb.q = []

/-- `Δ ⊢ S` of v0.13.8 with the promise contexts `Πᵢ` of the tasks made explicit. *A
well-typed state is settled* (`toSettled`). -/
structure WTW13 (P : Program) (Δ : NCtx) (S : State13) (Pis : Ident → PCtx) : Prop
    extends WTW13U P Δ S Pis, State13.Settled S

/-- `Δ ⊢ S` of v0.13.8. -/
def WT13 (P : Program) (Δ : NCtx) (S : State13) : Prop := ∃ Pis : Ident → PCtx, WTW13 P Δ S Pis

/-- A well-typed state is settled. -/
theorem WT13.settled {P : Program} {Δ : NCtx} {S : State13} (h : WT13 P Δ S) : S.Settled :=
  h.elim fun _ hw => hw.toSettled

end StreamLog
