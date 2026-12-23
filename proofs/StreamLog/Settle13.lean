/-
StreamLog v0.13.8, §4.2, Theorem 1: settling makes the state well-typed (`settle_wt`).

A rule may leave a group without members, and a channel abandoned with a full queue; the
state it gives satisfies `WTW13U`, all of `Δ ⊢ S` but that the state is settled.
Settling removes the groups without members and resolves their capabilities, and empties
the abandoned queues and poisons their capabilities: both sides of the ownership equation
lose the same entries (§4, *Theorem 1*). The state after it is settled (`settle_settled`),
because settling changes neither the reachable names (`reach_settle`) nor the members of a
group (§3.1).

Hypothesis (P\*): `Program.OutcomesTyped`, the values `std::done` and `std::failed(⌜e⌝)` have
the type `std::outcome` (the prelude of §1.9 is declared).
-/
import StreamLog.ConfigTyping13

namespace StreamLog

/-- The prelude's `std::outcome`: what a group reports is a value of it. -/
def Program.OutcomesTyped (P : Program) : Prop :=
  ∀ (Δ : NCtx) (o : Option Err), HasTy P.D Δ Ctx.empty (outcomeOf o) outcomeTy

section Settle

variable {S : State13}

/-! ### Groups under settling -/

theorem Anc.trans {g h k : GName} (h₁ : Anc S g h) (h₂ : Anc S h k) : Anc S g k := by
  induction h₁ with
  | refl => exact h₂
  | up hG hp _ ih => exact .up hG hp (ih h₂)

/-- A group lies above the group of a member of it: it has that member. -/
theorem HasMember.up {g g' : GName} {ge : GEntry} (h : HasMember S g) (hG : S.G g = some ge)
    (hp : ge.parent = some g') : HasMember S g' := by
  obtain ⟨i, t, g₀, hT, hg, ha⟩ := h
  exact ⟨i, t, g₀, hT, hg, ha.trans (.up hG hp (.refl _))⟩

theorem HasMember.below {g h : GName} (hm : HasMember S g) (ha : Anc S g h) : HasMember S h := by
  obtain ⟨i, t, g₀, hT, hg, ha₀⟩ := hm
  exact ⟨i, t, g₀, hT, hg, ha₀.trans ha⟩

open Classical in
theorem settle_G {g : GName} : (settle S).G g = if HasMember S g then S.G g else none := rfl

theorem settle_G_some {g : GName} {ge : GEntry} :
    (settle S).G g = some ge ↔ S.G g = some ge ∧ HasMember S g := by
  classical
  rw [settle_G]
  split
  next hm => exact ⟨fun h => ⟨h, hm⟩, fun h => h.1⟩
  next hm => exact ⟨fun h => (by cases h), fun h => absurd h.2 hm⟩

/-- A path of parents from a group with a member survives settling. -/
theorem anc_settle {g h : GName} (hm : HasMember S g) (ha : Anc S g h) : Anc (settle S) g h := by
  induction ha with
  | refl => exact .refl _
  | @up g g' h ge hG hp _ ih =>
    exact .up (settle_G_some.mpr ⟨hG, hm⟩) hp (ih (hm.up hG hp))

theorem anc_of_settle {g h : GName} (ha : Anc (settle S) g h) : Anc S g h := by
  induction ha with
  | refl => exact .refl _
  | up hG hp _ ih => exact .up (settle_G_some.mp hG).1 hp ih

theorem reachTop_settle {g : GName} (ht : ReachTop S g) (hm : HasMember S g) :
    ReachTop (settle S) g := by
  induction ht with
  | top hG hp => exact .top (settle_G_some.mpr ⟨hG, hm⟩) hp
  | up hG hp _ ih => exact .up (settle_G_some.mpr ⟨hG, hm⟩) hp (ih (hm.up hG hp))

theorem hasMember_settle {g : GName} (hm : HasMember S g) : HasMember (settle S) g := by
  obtain ⟨i, t, g₀, hT, hg, ha⟩ := hm
  exact ⟨i, t, g₀, hT, hg, anc_settle ⟨i, t, g₀, hT, hg, .refl _⟩ ha⟩

/-! ### Mailboxes under settling -/

open Classical in
theorem settle_M_eq {c : Name} :
    (settle S).M c = (S.M c).map (fun mb => if Abandoned S c then { mb with q := [] } else mb) :=
  rfl

theorem settle_M_of {c : Name} {mb : MBox} (h : S.M c = some mb) :
    ∃ mb', (settle S).M c = some mb' ∧ mb'.ends = mb.ends ∧ mb'.κ = mb.κ ∧
      ((mb'.q = mb.q ∧ ¬ Abandoned S c) ∨ (mb'.q = [] ∧ Abandoned S c)) := by
  classical
  rw [settle_M_eq, h]
  by_cases ha : Abandoned S c
  · refine ⟨{ mb with q := [] }, ?_, rfl, rfl, Or.inr ⟨rfl, ha⟩⟩
    simp only [Option.map, ha, ite_true]
  · refine ⟨mb, ?_, rfl, rfl, Or.inl ⟨rfl, ha⟩⟩
    simp only [Option.map, ha, ite_false]

theorem settle_M_some {c : Name} {mb' : MBox} (h : (settle S).M c = some mb') :
    ∃ mb, S.M c = some mb ∧ mb'.ends = mb.ends ∧ mb'.κ = mb.κ ∧
      ((mb'.q = mb.q ∧ ¬ Abandoned S c) ∨ (mb'.q = [] ∧ Abandoned S c)) := by
  cases hc : S.M c with
  | none =>
    classical
    rw [settle_M_eq, hc] at h
    cases h
  | some mb =>
    obtain ⟨mb'', h'', he, hk, hq⟩ := settle_M_of hc
    rw [h''] at h
    cases h
    exact ⟨mb, rfl, he, hk, hq⟩

theorem settle_M_none {c : Name} : (settle S).M c = none ↔ S.M c = none := by
  classical
  rw [settle_M_eq]
  cases S.M c <;> simp

theorem settle_isEnd {n : Name} : (settle S).IsEnd n ↔ S.IsEnd n := by
  constructor
  · rintro ⟨c, mb', h, hn⟩
    obtain ⟨mb, h₀, he, _⟩ := settle_M_some h
    exact ⟨c, mb, h₀, by unfold MBox.HasEnd at hn ⊢; rw [← he]; exact hn⟩
  · rintro ⟨c, mb, h, hn⟩
    obtain ⟨mb', h', he, _⟩ := settle_M_of h
    exact ⟨c, mb', h', by unfold MBox.HasEnd at hn ⊢; rw [he]; exact hn⟩

/-! ### The store under settling -/

/-- `φ!` is the capability of a group that ends. -/
def Ends (S : State13) (φ : Name) : Prop :=
  ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g

/-- `φ!` is in a message of an abandoned queue. -/
def Drops (S : State13) (φ : Name) : Prop :=
  ∃ c mb m, S.M c = some mb ∧ Abandoned S c ∧ m ∈ mb.q ∧ φ ∈ m.caps

open Classical in
theorem settle_Φ_eq {φ : Name} : (settle S).Φ φ =
    if h : Ends S φ then
      some (.val (outcomeOf (Classical.choose (Classical.choose_spec h)).mark))
    else if Drops S φ then some (.err .dropped) else S.Φ φ := rfl

theorem settle_Φ_ends {φ : Name} (h : Ends S φ) :
    ∃ o, (settle S).Φ φ = some (.val (outcomeOf o)) := by
  classical
  rw [settle_Φ_eq]
  split
  next => exact ⟨_, rfl⟩
  next hn => exact absurd h hn

theorem settle_Φ_drops {φ : Name} (h₁ : ¬ Ends S φ) (h₂ : Drops S φ) :
    (settle S).Φ φ = some (.err .dropped) := by
  classical
  rw [settle_Φ_eq]
  split
  next h => exact absurd h h₁
  next => first | rfl | (split <;> first | rfl | contradiction)

theorem settle_Φ_keep {φ : Name} (h₁ : ¬ Ends S φ) (h₂ : ¬ Drops S φ) :
    (settle S).Φ φ = S.Φ φ := by
  classical
  rw [settle_Φ_eq]
  split
  next h => exact absurd h h₁
  next => first | rfl | (split <;> first | rfl | contradiction)

end Settle

/-! ### Settling keeps the state well-typed -/

section SettleWT

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

theorem StatusCoh13.mono_ends {S' : State13} {Q : Proc} {s : Status}
    (hM : ∀ c mb, S.M c = some mb → ∃ mb', S'.M c = some mb' ∧ mb'.ends = mb.ends)
    (h : StatusCoh13 S Q s) : StatusCoh13 S' Q s := by
  have base : ∀ (c : Name) (mb mb' : MBox) (k : Name), mb'.ends = mb.ends → mb.Base c k →
      mb'.Base c k := by
    intro c mb mb' k he hb
    rcases hb with hb | hb
    · exact Or.inl hb
    · exact Or.inr (by unfold MBox.HasEnd at hb ⊢; rw [he]; exact hb)
  cases s with
  | run => exact trivial
  | srch Ξ A => exact h
  | waitf φ => exact h
  | waitc c =>
    obtain ⟨mb, hc, hr⟩ := h
    obtain ⟨mb', hc', he⟩ := hM c mb hc
    refine ⟨mb', hc', ?_⟩
    rcases hr with ⟨k, x, ys, Q', hv, hb⟩ | ⟨k, x, ys, Q₁, Q₂, hv, hb⟩
    · exact Or.inl ⟨k, x, ys, Q', hv, base c mb mb' k he hb⟩
    · exact Or.inr ⟨k, x, ys, Q₁, Q₂, hv, base c mb mb' k he hb⟩
  | blk c =>
    obtain ⟨mb, hc, k, t, ws, Q', hv, hb⟩ := h
    obtain ⟨mb', hc', he⟩ := hM c mb hc
    exact ⟨mb', hc', k, t, ws, Q', hv, base c mb mb' k he hb⟩

theorem mem_getElem? {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ k : Nat, l[k]? = some a := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, by rw [List.getElem?_eq_getElem hk, e]⟩

/-- A capability is in the messages of at most one channel. -/
theorem WTW13U.msg_unique (h : WTW13U P Δ S Pis) {c₁ c₂ : Name} {mb₁ mb₂ : MBox} {m₁ m₂ : Msg}
    {φ : Name} (h₁ : S.M c₁ = some mb₁) (hm₁ : m₁ ∈ mb₁.q) (hφ₁ : φ ∈ m₁.caps)
    (h₂ : S.M c₂ = some mb₂) (hm₂ : m₂ ∈ mb₂.q) (hφ₂ : φ ∈ m₂.caps) : c₁ = c₂ := by
  obtain ⟨k₁, hk₁⟩ := mem_getElem? hm₁
  obtain ⟨k₂, hk₂⟩ := mem_getElem? hm₂
  exact (h.mm c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ φ h₁ hk₁ hφ₁ h₂ hk₂ hφ₂).1

/-- Settling keeps every reachable name, when the futures it resolves were unbound. -/
theorem reach_settle (hE : ∀ φ, Ends S φ → S.Φ φ = some .unbound)
    (hD : ∀ φ, Drops S φ → S.Φ φ = some .unbound) : ∀ {n : Name}, Reach S n → Reach (settle S) n := by
  intro n h
  induction h with
  | proc hT hn => exact .proc hT hn
  | @fut φ v n _ hΦ hn ih =>
    have hkeep : (settle S).Φ φ = some (.val v) := by
      by_cases he : Ends S φ
      · rw [hE φ he] at hΦ; cases hΦ
      by_cases hd : Drops S φ
      · rw [hD φ hd] at hΦ; cases hΦ
      rw [settle_Φ_keep he hd]; exact hΦ
    exact .fut ih hkeep hn
  | @msgC c mb m n hr hM hm hn ih =>
    obtain ⟨mb', h', _, _, hq⟩ := settle_M_of hM
    rcases hq with ⟨hq, _⟩ | ⟨_, hab⟩
    · exact .msgC ih h' (hq ▸ hm) hn
    · obtain ⟨_, _, hnr, _⟩ := hab
      exact absurd hr hnr
  | @msgM c cp cm mb m n hr hM he hm hn ih =>
    obtain ⟨mb', h', he', _, hq⟩ := settle_M_of hM
    rcases hq with ⟨hq, _⟩ | ⟨_, hab⟩
    · exact .msgM ih h' (he'.trans he) (hq ▸ hm) hn
    · obtain ⟨mb₀, hM₀, _, hncm⟩ := hab
      rw [hM] at hM₀; cases hM₀
      exact absurd hr (hncm cp cm he)

/-- The state after settling is settled: settling once is enough (§3.1). -/
theorem settle_settled (hE : ∀ φ, Ends S φ → S.Φ φ = some .unbound)
    (hD : ∀ φ, Drops S φ → S.Φ φ = some .unbound) : (settle S).Settled := by
  refine ⟨fun g ge hG => hasMember_settle (settle_G_some.mp hG).2, fun c mb' h hab => ?_⟩
  obtain ⟨mb, hM, he, _, hq⟩ := settle_M_some h
  rcases hq with ⟨_, hna⟩ | ⟨hq, _⟩
  · exfalso
    apply hna
    obtain ⟨mb'', h'', hnr, hncm⟩ := hab
    rw [h] at h''; cases h''
    exact ⟨mb, hM, fun hr => hnr (reach_settle hE hD hr),
      fun cp cm he₀ hr => hncm cp cm (he.trans he₀) (reach_settle hE hD hr)⟩
  · exact hq

theorem WTW13U.settle_settled (h : WTW13U P Δ S Pis) : (settle S).Settled :=
  _root_.StreamLog.settle_settled
    (fun φ ⟨g, ge, hG, hc, _⟩ => h.grpOwn φ ⟨g, ge, hG, hc⟩)
    (fun φ ⟨c, mb, m, hc, _, hm, hφ⟩ => h.msgOwn φ ⟨c, mb, m, hc, hm, hφ⟩)

/-- **Settling makes the state well-typed**: it keeps `WTW13U`, and the result is settled. -/
theorem settle_wt (hout : P.OutcomesTyped) (h : WTW13U P Δ S Pis) :
    WTW13 P Δ (settle S) Pis := by
  -- the owned futures that settling resolves are exactly the capabilities of the groups
  -- that end and of the messages that are dropped
  have hEnds_grp : ∀ φ, Ends S φ → GrpOwns S φ := fun φ ⟨g, ge, hG, hc, _⟩ => ⟨g, ge, hG, hc⟩
  have hDrops_msg : ∀ φ, Drops S φ → MsgOwns S φ :=
    fun φ ⟨c, mb, m, hM, _, hm, hφ⟩ => ⟨c, mb, m, hM, hm, hφ⟩
  have hΦdom : ∀ φ, (settle S).Φ φ ≠ none ↔ S.Φ φ ≠ none := by
    intro φ
    by_cases he : Ends S φ
    · obtain ⟨o, ho⟩ := settle_Φ_ends he
      rw [ho, h.grpOwn φ (hEnds_grp φ he)]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    by_cases hd : Drops S φ
    · rw [settle_Φ_drops he hd, h.msgOwn φ (hDrops_msg φ hd)]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    rw [settle_Φ_keep he hd]
  have hMdom : ∀ c, (settle S).M c ≠ none ↔ S.M c ≠ none := fun c =>
    not_congr settle_M_none
  -- a message of the settled state is one of the old state, at a channel not abandoned
  have hmsg : ∀ c mb' m, (settle S).M c = some mb' → m ∈ mb'.q →
      ∃ mb, S.M c = some mb ∧ m ∈ mb.q ∧ ¬ Abandoned S c := by
    intro c mb' m h' hm
    obtain ⟨mb, h₀, _, _, hq⟩ := settle_M_some h'
    rcases hq with ⟨e, ha⟩ | ⟨e, _⟩
    · exact ⟨mb, h₀, e ▸ hm, ha⟩
    · rw [e] at hm; exact absurd hm List.not_mem_nil
  have hMsg' : ∀ φ, MsgOwns (settle S) φ → MsgOwns S φ ∧ ¬ Drops S φ := by
    rintro φ ⟨c, mb', m, h', hm, hφ⟩
    obtain ⟨mb, h₀, hm₀, ha⟩ := hmsg c mb' m h' hm
    refine ⟨⟨c, mb, m, h₀, hm₀, hφ⟩, ?_⟩
    rintro ⟨c₂, mb₂, m₂, h₂, ha₂, hm₂, hφ₂⟩
    have e := h.msg_unique h₀ hm₀ hφ h₂ hm₂ hφ₂
    subst e
    exact ha ha₂
  have hGrp' : ∀ φ, GrpOwns (settle S) φ → GrpOwns S φ ∧ ¬ Ends S φ := by
    rintro φ ⟨g, ge, hG, hc⟩
    obtain ⟨hG₀, hm⟩ := settle_G_some.mp hG
    refine ⟨⟨g, ge, hG₀, hc⟩, ?_⟩
    rintro ⟨g₂, ge₂, hG₂, hc₂, hm₂⟩
    have e := h.gg g g₂ ge ge₂ hG₀ hG₂ (hc.trans hc₂.symm)
    subst e
    exact hm₂ hm
  -- an owner of the old state that is kept owns a future that stays unbound
  have hkeep : ∀ φ, ¬ Ends S φ → ¬ Drops S φ → (settle S).Φ φ = S.Φ φ :=
    fun φ he hd => settle_Φ_keep he hd
  have htask_keep : ∀ i φ, Pis i (.fut φ) ≠ none → (settle S).Φ φ = S.Φ φ := fun i φ hp =>
    hkeep φ (fun he => h.tg i φ hp (hEnds_grp φ he)) (fun hd => h.tm i φ hp (hDrops_msg φ hd))
  refine
    { finΦ := ?_, finM := ?_, finT := h.finT, finG := ?_, dom := ?_, disj := ?_,
      agree := h.agree, store := ?_, mbox := ?_, grpTop := ?_, grpCap := ?_,
      grpOfTask := ?_, grpMarked := ?_, tasks := ?_, empty := h.empty, pvar := h.pvar,
      taskOwn := ?_, msgOwn := ?_, grpOwn := ?_, owned := ?_, tt := h.tt, tm := ?_, tg := ?_,
      mg := ?_, mm := ?_, gg := ?_, toSettled := h.settle_settled }
  · obtain ⟨l, hl⟩ := h.finΦ
    exact ⟨l, fun n hn => hl n ((hΦdom n).mp hn)⟩
  · obtain ⟨l, hl⟩ := h.finM
    exact ⟨l, fun n hn => hl n ((hMdom n).mp hn)⟩
  · obtain ⟨l, hl⟩ := h.finG
    refine ⟨l, fun g hg => hl g ?_⟩
    cases hG : (settle S).G g with
    | none => exact absurd hG hg
    | some ge => rw [(settle_G_some.mp hG).1]; exact fun e => by cases e
  · intro n
    rw [hΦdom, hMdom, settle_isEnd]
    exact h.dom n
  · intro n hn
    exact h.disj n ((hMdom n).mp hn)
  · intro φ f hf
    by_cases he : Ends S φ
    · obtain ⟨o, ho⟩ := settle_Φ_ends he
      rw [ho] at hf
      cases hf
      obtain ⟨g, ge, hG, hc, _⟩ := he
      refine ⟨outcomeTy, hc ▸ h.grpCap g ge hG, fun v e => ?_⟩
      cases e
      exact hout Δ o
    by_cases hd : Drops S φ
    · rw [settle_Φ_drops he hd] at hf
      cases hf
      obtain ⟨τ, hτ, _⟩ := h.store φ .unbound (h.msgOwn φ (hDrops_msg φ hd))
      exact ⟨τ, hτ, fun v e => by cases e⟩
    · rw [settle_Φ_keep he hd] at hf
      exact h.store φ f hf
  · intro c mb' h'
    obtain ⟨mb, h₀, he, hk, hq⟩ := settle_M_some h'
    obtain ⟨τ, σs, hΔ, hlen, hends, hmsgs⟩ := h.mbox c mb h₀
    refine ⟨τ, σs, hΔ, ?_, ?_, ?_⟩
    · rcases hq with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e, hk]; exact hlen
      · rw [e]; exact Nat.zero_le _
    · intro cp cm hc; rw [he] at hc; exact hends cp cm hc
    · intro m hm
      rcases hq with ⟨e, _⟩ | ⟨e, _⟩
      · exact hmsgs m (e ▸ hm)
      · rw [e] at hm; exact absurd hm List.not_mem_nil
  · intro g ge hG
    obtain ⟨hG₀, hm⟩ := settle_G_some.mp hG
    exact reachTop_settle (h.grpTop g ge hG₀) hm
  · intro g ge hG
    exact h.grpCap g ge (settle_G_some.mp hG).1
  · intro i t g hT hg
    have hm : HasMember S g := ⟨i, t, g, hT, hg, .refl _⟩
    cases hG : S.G g with
    | none => exact absurd hG (h.grpOfTask i t g hT hg)
    | some ge => rw [settle_G_some.mpr ⟨hG, hm⟩]; exact fun e => by cases e
  · intro g k ge ge' ha hG hmk hG'
    exact h.grpMarked g k ge ge' (anc_of_settle ha) (settle_G_some.mp hG).1 hmk
      (settle_G_some.mp hG').1
  · intro i t hT
    have ht := h.tasks i t hT
    refine ⟨ht.proc, ht.coh.mono_ends (fun c mb hc => ?_), ht.inv⟩
    obtain ⟨mb', h', he, _⟩ := settle_M_of hc
    exact ⟨mb', h', he⟩
  · intro i φ τ hp
    rw [htask_keep i φ (by rw [hp]; exact fun e => by cases e)]
    exact h.taskOwn i φ τ hp
  · intro φ hφ
    obtain ⟨hm, hd⟩ := hMsg' φ hφ
    rw [hkeep φ (fun he => h.mg φ hm (hEnds_grp φ he)) hd]
    exact h.msgOwn φ hm
  · intro φ hφ
    obtain ⟨hg, he⟩ := hGrp' φ hφ
    rw [hkeep φ he (fun hd => h.mg φ (hDrops_msg φ hd) hg)]
    exact h.grpOwn φ hg
  · intro φ hφ
    have he : ¬ Ends S φ := fun he => by
      obtain ⟨o, ho⟩ := settle_Φ_ends he; rw [ho] at hφ; cases hφ
    have hd : ¬ Drops S φ := fun hd => by
      rw [settle_Φ_drops he hd] at hφ; cases hφ
    rw [hkeep φ he hd] at hφ
    rcases h.owned φ hφ with ho | ⟨c, mb, m, hM, hm, hc⟩ | ⟨g, ge, hG, hc⟩
    · exact Or.inl ho
    · obtain ⟨mb', h', _, _, hq⟩ := settle_M_of hM
      rcases hq with ⟨e, _⟩ | ⟨_, ha⟩
      · exact Or.inr (Or.inl ⟨c, mb', m, h', e ▸ hm, hc⟩)
      · exact absurd ⟨c, mb, m, hM, ha, hm, hc⟩ hd
    · by_cases hm : HasMember S g
      · exact Or.inr (Or.inr ⟨g, ge, settle_G_some.mpr ⟨hG, hm⟩, hc⟩)
      · exact absurd ⟨g, ge, hG, hc, hm⟩ he
  · intro i φ hp hφ
    exact h.tm i φ hp (hMsg' φ hφ).1
  · intro i φ hp hφ
    exact h.tg i φ hp (hGrp' φ hφ).1
  · intro φ hm hg
    exact h.mg φ (hMsg' φ hm).1 (hGrp' φ hg).1
  · intro c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ φ h₁ hk₁ hφ₁ h₂ hk₂ hφ₂
    obtain ⟨mb₁₀, h₁₀, _, _, hq₁⟩ := settle_M_some h₁
    obtain ⟨mb₂₀, h₂₀, _, _, hq₂⟩ := settle_M_some h₂
    rcases hq₁ with ⟨e₁, _⟩ | ⟨e₁, _⟩
    · rcases hq₂ with ⟨e₂, _⟩ | ⟨e₂, _⟩
      · rw [e₁] at hk₁; rw [e₂] at hk₂
        exact h.mm c₁ c₂ mb₁₀ mb₂₀ k₁ k₂ m₁ m₂ φ h₁₀ hk₁ hφ₁ h₂₀ hk₂ hφ₂
      · rw [e₂] at hk₂; cases hk₂
    · rw [e₁] at hk₁; cases hk₁
  · intro g₁ g₂ ge₁ ge₂ h₁ h₂ e
    exact h.gg g₁ g₂ ge₁ ge₂ (settle_G_some.mp h₁).1 (settle_G_some.mp h₂).1 e

end SettleWT

end StreamLog
