/-
StreamLog v0.11, §4.3: **Theorem 4(a) (@gpu transparency)**.

R-TAB-ALL / R-TAB-FAIL and R-GPU-ALL / R-GPU-FAIL have identical premises and
conclusions: the development states them as one rule each (`LStep.bulkAll`,
`Raises.bulkFail`) for every keyword other than `dfs`. So a task at
`d = @gpu all(t : p(ū))` and the same task at `d = tabled all(t : p(ū))` have the same
transitions, with the same label, store, mailboxes and successor (`theorem4_a_step`), and
raise the same errors (`theorem4_a_raises`); no other rule applies to either
(`LStep.bulk_inv`, `Raises.bulk_inv`). As the specification says, this holds by
construction and validates no backend: that an engine computes `ext(p)` is the backend
obligation of §3.6, tested, not proved. The other tasks of a state do not depend on the
keyword, so the two states have the same transitions up to the keyword; that last step,
over `TStep` and `Step`, is not mechanized.
-/
import StreamLog.Dynamic

namespace StreamLog

variable {P : Program}

/-- A task at a bulk query in status `run` makes no step but R-TAB-ALL / R-GPU-ALL. -/
theorem LStep.bulk_inv {others : Name → Prop} {Φ Φ' : FStore} {M M' : MBoxes} {kd : AllKind}
    {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {l : Label} {t' : Task}
    (hk : kd ≠ .dfs) (h : LStep P others Φ M ⟨.act (.all kd d t p ū) Q, .run⟩ l Φ' M' t') :
    ∃ q s θ, p = .user q ∧ SetOf P (BulkAns P t q.sym ū) s ∧ IsMgu θ [d] [s] ∧
      l = .tau ∧ Φ' = Φ ∧ M' = M ∧ t' = ⟨Q.subst θ, .run⟩ := by
  cases h with
  | bulkAll _ hs hθ => exact ⟨_, _, _, rfl, hs, hθ, rfl, rfl, rfl, rfl⟩
  | query hq =>
    cases hq
    exact absurd rfl hk

/-- A task at a bulk query in status `run` raises no error but R-TAB-FAIL / R-GPU-FAIL. -/
theorem Raises.bulk_inv {Φ : FStore} {kd : AllKind} {d t : Term} {p : PredSym}
    {ū : List Term} {Q : Proc} {e : Err}
    (h : Raises P Φ ⟨.act (.all kd d t p ū) Q, .run⟩ e) :
    ∃ q s, p = .user q ∧ kd ≠ .dfs ∧ SetOf P (BulkAns P t q.sym ū) s ∧
      ¬ Unifiable [d] [s] ∧ e = .fail := by
  cases h with
  | bulkFail hk hs hu => exact ⟨_, _, rfl, hk, hs, hu, rfl⟩

/-- **Theorem 4(a), the steps.** A task at `@gpu all` and the same task at `tabled all`
have the same transitions. -/
theorem theorem4_a_step {others : Name → Prop} {Φ Φ' : FStore} {M M' : MBoxes}
    {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {l : Label} {t' : Task} :
    LStep P others Φ M ⟨.act (.all .gpu d t p ū) Q, .run⟩ l Φ' M' t' ↔
      LStep P others Φ M ⟨.act (.all .tabled d t p ū) Q, .run⟩ l Φ' M' t' := by
  constructor
  · intro h
    obtain ⟨q, s, θ, rfl, hs, hθ, rfl, rfl, rfl, rfl⟩ := LStep.bulk_inv (by decide) h
    exact .bulkAll (by decide) hs hθ
  · intro h
    obtain ⟨q, s, θ, rfl, hs, hθ, rfl, rfl, rfl, rfl⟩ := LStep.bulk_inv (by decide) h
    exact .bulkAll (by decide) hs hθ

/-- **Theorem 4(a), the errors.** A task at `@gpu all` and the same task at `tabled all`
raise the same errors. -/
theorem theorem4_a_raises {Φ : FStore} {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc}
    {e : Err} :
    Raises P Φ ⟨.act (.all .gpu d t p ū) Q, .run⟩ e ↔
      Raises P Φ ⟨.act (.all .tabled d t p ū) Q, .run⟩ e := by
  constructor
  · intro h
    obtain ⟨q, s, rfl, _, hs, hu, rfl⟩ := Raises.bulk_inv h
    exact .bulkFail (by decide) hs hu
  · intro h
    obtain ⟨q, s, rfl, _, hs, hu, rfl⟩ := Raises.bulk_inv h
    exact .bulkFail (by decide) hs hu

end StreamLog
