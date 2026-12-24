/-
StreamLog v0.13.12, §3.6 and §4.3: **a program that the definition of *flat* refuses, and has to:
a `+` position that is not a relation position**.

```
pred p(+ch(int))                p(c) :- 0
```

`p` is declared eligible. It is not eligible by §3.6: its `+` position is not a relation position,
because the type `ch(int)` is not a set over a row type (`not_flat`), so the program does not
satisfy `Program.Standing13` (`not_standing`). It satisfies everything that finiteness and Theorems
1 to 3 need, `Program.Core13` (`core`), and `Program.AggSet` and `Program.AggPicks` as well.

`answers_differ`: in a world with a channel `c` the query `p(c)` is realized, and the depth-first
search of `all(1 : p(c))` ends with `{1}`; `ext(p)` has no row for `c`, because the rows of an
extension are values of the empty world, so `tabled all` has the answer `{}`. The conclusion of
`theorem4_b_answers_v13` is false for this program: Theorem 4(b) needs the definition of §3.6 and
not only `Program.Core13`.
-/
import StreamLog.RegressionExt

namespace StreamLog

namespace RRel

open Fx FxT

def chInt : Ty := .ch int
def pSig : List (IO × Ty) := [(.inp, chInt)]

def D : Decls :=
  { RWF.D with
    predSig := fun q => if q = "p" then some pSig else none
    builtinSig := fun _ => none
    gpuEligible := fun q => q = "p" }

def cls (q : Sym) : List (List Var × Goal) := if q = "p" then [([0], .nil)] else []

def lev : Sym → Nat := fun _ => 0

def P : Program where
  D := D
  predVariants := clauseVariants D cls
  procVariant := procVariants D
  lt := Term.Prec RWF.rank
  bulkExt := fun _ _ => False
  interp := fun _ _ => False
  completions := fun _ _ => []
  aggregate := fun _ _ => none

theorem cls_mem {q : Sym} {c : List Var × Goal} (h : c ∈ cls q) : q = "p" ∧ c = ([0], .nil) := by
  unfold cls at h
  split at h
  · rename_i e; exact ⟨e, List.mem_singleton.1 h⟩
  · cases h

theorem predSig_some {q : Sym} {sig : List (IO × Ty)} (h : D.predSig q = some sig) :
    q = "p" ∧ sig = pSig := by
  have h' : (if q = "p" then some pSig else none) = some sig := h
  split at h'
  · rename_i e; exact ⟨e, (Option.some.inj h').symm⟩
  · cases h'

theorem clauses : P.ClausesOk cls where
  pred := fun q sig₀ hq c hc => by
    obtain ⟨rfl, rfl⟩ := cls_mem hc
    obtain ⟨_, rfl⟩ := predSig_some hq
    exact ⟨rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      .nil fun z hz => by rcases hz with hz | hz <;> exact hz.elim⟩
  proc := fun q ys B h => by
    obtain ⟨rfl, rfl, rfl⟩ := RWF.procClause_some h
    refine ⟨[.val .inp int], rfl, ⟨rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      trivial, ?_⟩⟩
    refine .newc (show D.ext 1 = none by decide) ?_
    refine .send (τ := int) (.chan rfl) ?_ (.var (m := .g) rfl) ?_ ?_
    · intro x hx; cases hx
    · intro x hx
      cases List.mem_singleton.mp hx
      rfl
    · exact .nil (fun x hx => hx.elim) (fun _ => rfl)

theorem reachable {q : Sym} (h : PReach cls "p" q) : q = "p" := by
  induction h with
  | refl => rfl
  | step _ hc hq _ =>
    obtain ⟨_, rfl⟩ := cls_mem hc
    exact hq.elim

/-- Everything that `Program.Core13` asks holds. -/
theorem core : P.Core13 cls lev where
  extCh := RWF.okC.extCh
  extFin := RWF.okC.extFin
  extClosed := RWF.okC.extClosed
  external := fun c τ h => ⟨by
    cases (RWF.ext_some h).2
    exact Ty.NameFree.base D .int, by
    cases (RWF.ext_some h).2
    exact .base .int⟩
  dataWF := RWF.okC.dataWF
  prelude := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  defined := RWF.wf.defined
  finite := ⟨["p"], fun q hq => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hq
    rw [(cls_mem hc).1]; exact List.mem_singleton_self _⟩
  clauses := clauses
  instances := RWF.wf.instances
  strat := fun q c hc => by obtain ⟨_, rfl⟩ := cls_mem hc; trivial
  flat := by
    rintro _ rfl
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro q hq
      cases reachable hq
      exact ⟨pSig, rfl, fun e he => by cases List.mem_singleton.1 he; rfl⟩
    · intro q _ c hc; obtain ⟨_, rfl⟩ := cls_mem hc; trivial
    · intro q _ c hc q' hq'; obtain ⟨_, rfl⟩ := cls_mem hc; exact hq'.elim
    · intro q _
      exact .inl fun c hc q' hq' => by obtain ⟨_, rfl⟩ := cls_mem hc; exact hq'.elim
  preds := fun _ _ => Iff.rfl
  procs := fun _ _ _ => Iff.rfl
  order := orderOk_of_prec (rank := RWF.rank)
    ⟨RWF.rankOk.consts, RWF.rankOk.cons, RWF.rankOk.mixed⟩ (fun _ _ => Iff.rfl)
  builtins := fun _ _ h => by cases h
  interp := fun _ _ h => h.elim
  aggregates := fun _ _ _ _ _ _ _ _ h => by cases h

theorem aggSet : P.AggSet := fun _ _ _ _ => rfl

theorem aggPicks : P.AggPicks := fun _ _ _ _ h => by cases h

/-- The `+` position of `p` has a type with names. -/
theorem not_relInputs : ¬ P.D.RelInputs "p" := fun h =>
  h pSig rfl _ List.mem_cons_self rfl .ch

/-- **`p` is not flat** (§3.6): `ch(int)` is not a set over a row type. -/
theorem not_flat (ρ : Sym → Nat) : ¬ Flat36 P.D cls ρ "p" := fun F => by
  obtain ⟨sig, hs, h⟩ := F.sig "p" .refl
  obtain ⟨_, rfl⟩ := predSig_some hs
  obtain ⟨τ, e, _⟩ := (h _ List.mem_cons_self).2 rfl
  cases e

/-- So the program does not satisfy the standing hypotheses. -/
theorem not_standing (ℓ : Sym → Nat) : ¬ P.Standing13 cls ℓ := fun h => by
  obtain ⟨ρ, F⟩ := h.eligible "p" rfl
  exact not_flat ρ F

/-- The world with one channel of integers. -/
def Δ : NCtx := fun n => if n = 7 then some chInt else none

theorem query : Realized P.D Δ (.user (.plain "p")) [.name 7] :=
  ⟨Ctx.empty, _, Ctx.allU_empty, pSig, ⟨pSig, rfl, instSubst_id, (Schema.inst_id pSig).symm⟩,
    .cons (.chan rfl) (fun _ x hx => by cases hx) .nil, rfl⟩

/-- **Without relation positions the bulk answer and the depth-first answer differ**: the search of
`all(1 : p(c))` ends with `1` collected, and no row of `ext(p)` matches `c`. -/
theorem answers_differ (d : Term) (Q : Proc) :
    Star (SearchStep13 (P.spec cls lev)
        (.act (.all .dfs d (lit 1) (.user (.plain "p")) [.name 7]) Q))
      ([rootBranch (.user (.plain "p")) [.name 7]], []) ([], [lit 1]) ∧
    ¬ ∃ ā η, P.ExtOf cls lev "p" ā ∧ IsMgu η [.name 7] ā := by
  constructor
  · rw [searchStep13_eq]
    have h₁ : SStep (P.spec cls lev) [rootBranch (.user (.plain "p")) [.name 7]]
        [([.name 7], .nil)] := by
      refine SStep.call (Ξ := []) (cs := [([0], .nil)]) ?_ ?_
      · exact ⟨⟨pSig, rfl⟩, ⟨instSubst_id, ⟨Ren.id, rfl⟩, trivial⟩⟩
      · intro c hc z hz
        cases List.mem_singleton.1 hc
        simp [Term.varsL, Term.vars, Goal.vars]
    have h₂ : IsMgu Subst.empty [.name 7] [.name 7] :=
      ⟨rfl, fun θ _ x => by simp [Subst.app, Subst.empty, Term.subst], fun x h => absurd rfl h,
        fun _ _ h => by cases h⟩
    refine (Star.refl.tail (SearchStep.of_step .all h₁)).tail ?_
    exact SearchStep.of_yield (A := []) (t := lit 1) h₂
  · rintro ⟨ā, η, ⟨_, sig, hsig, hl, hin, _⟩, hη⟩
    obtain ⟨_, rfl⟩ := predSig_some hsig
    have hu := hη.unif
    match ā, hl with
    | [v], _ =>
      obtain ⟨hv, hty⟩ := hin (.inp, chInt) v List.mem_cons_self rfl
      have hv' : v.vars = [] := List.eq_nil_iff_forall_not_mem.2 hv
      simp only [Term.substL, Term.subst, List.cons.injEq, and_true] at hu
      rw [Term.subst_no_vars hv'] at hu
      subst hu
      cases hty with
      | chan h => cases h

end RRel

end StreamLog
