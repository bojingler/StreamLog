/-
StreamLog v0.13.14, §3.7: **a program does not end with `δ` because two of its tasks write their new channels alike.**

Found on 2027-01-01, on the way to a machine that is proven to show every trace: in 1.0.0-beta.27 and 1.0.0-beta.28 `IsTrace` asked only that
the last state has no step as it is written. The rules speak of states up to the names of their binders (§1.4). So the program
`(νc:ch(int){1}) 0 | (νc:ch(int){1}) 0`, which ends with `✓` in every run, had the trace `δ` as well. The checker of runs computed right.
-/
import StreamLog.Run
import StreamLog.RegressionWF13

namespace StreamLog.RegressionEnds

open RWF

/-- As it is written, the state after R-PAR is dead. -/
example : Step13 W S_twin .dead none :=
  .haltDead ⟨1, fun e => by cases (show (some (⟨Q, .run⟩ : Task)) = none from e)⟩ twin_stuck

/-- **It is not at its end**: written with other names, it has a step. -/
theorem twin_not_dead : ¬ AtEnd W S_twin .dead := by
  intro h
  obtain ⟨S₁, ha, ℓ, S', hs, _⟩ := twin_progress (i := 1) (.inl rfl)
  cases h S₁ ha with
  | haltDead _ hno => exact hno ⟨ℓ, 1, S', hs⟩

end StreamLog.RegressionEnds
