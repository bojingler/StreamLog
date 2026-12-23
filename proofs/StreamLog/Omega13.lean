/-
StreamLog v0.13, §4.3: the auxiliary task `Ω` of Theorem 4(c) and the system in which the
state `S_Ω` runs.

`Ω` is no process of the language. A configuration `omega S` is the state `S` with its task
`i` read as `Ω`: of the process that `S` has at `i` only what §4 says `Ω` keeps is ever used,
that is its free names (so the same channels are closed and abandoned), its binders, its
capabilities (R-KILL poisons them) and its group. Its transitions (`OStep`):

* `other`: a step of another task, the rules of §3.3 with settling;
* `loop` (R-Ω): `⟨Ω, run⟩ —τ→ ⟨Ω, run⟩`, nothing else changes;
* `kill` (R-KILL): if the group of `Ω` has a mark, `Ω` is killed like the task it stands for
  ("its group never ends unless a member fails, in which case `Ω` is killed like the task it
  stands for", the paragraph of v0.13 in §4). What is left is a state of the calculus,
  `plain S'`, with its own transitions.

`omega S` has a transition whatever `S` is (R-Ω or R-KILL), so R-HALT does not apply to it.
-/
import StreamLog.Twin13

namespace StreamLog

/-- The state without the task `i`, whose process is `Q`, after R-KILL and before settling:
its futures are poisoned with `aborted` and its channels marked. -/
noncomputable def State13.killed (S : State13) (i : Ident) (Q : Proc) : State13 :=
  { S with Φ := poison S.Φ Q .aborted, M := markM S.M Q .aborted, T := setAt S.T i none }

/-- The state without the task `i`, whose process is `Q`, after R-ERROR with `e` and before
settling. In a group the groups get their marks. -/
noncomputable def State13.failed (S : State13) (i : Ident) (Q : Proc) (e : Err) : State13 :=
  { S with Φ := poison S.Φ Q e, M := markM S.M Q e, T := setAt S.T i none,
           G := match S.grp i with
             | none => S.G
             | some g => markG S g e }

/-- The label of R-ERROR: `err(e)` outside a group, `caught(e)` in one. -/
def State13.errLabel (S : State13) (i : Ident) (e : Err) : Label13 :=
  match S.grp i with
  | none => .err e
  | some _ => .caught e

/-- Configurations with a designated task `i` that is `Ω` (`omega`), or that is gone. -/
inductive OCfg where
  | omega (S : State13)
  | plain (S : State13)
  | halted

/-- The transitions of `S_Ω` (Theorem 4(c)), the designated task being `i`. -/
inductive OStep (P : Program) (i : Ident) : LTS OCfg where
  /-- the other tasks -/
  | other {S S' : State13} {ℓ : Label13} {a : Ident} :
      a ≠ i → TStep13 P S ℓ a S' → OStep P i (.omega S) ℓ (.omega S')
  /-- (R-Ω) -/
  | loop {S : State13} : ¬ Doomed S i → OStep P i (.omega S) .tau (.omega S)
  /-- (R-KILL) of `Ω` -/
  | kill {S : State13} {Q : Proc} {s : Status} :
      S.T i = some ⟨Q, s⟩ → Doomed S i →
      OStep P i (.omega S) .tau (.plain (settle (S.killed i Q)))
  /-- without `Ω`: the calculus -/
  | plain {S S' : State13} {ℓ : Label13} :
      Step13 P S ℓ (some S') → OStep P i (.plain S) ℓ (.plain S')
  | halt {S : State13} {ℓ : Label13} : Step13 P S ℓ none → OStep P i (.plain S) ℓ .halted

/-- The state with the designated task `i` at `(d = kd all(t : q(ū))) . Q`, in status `run`:
`S_all`, `S_tab` and `S_gpu` of Theorem 4 for the three keywords. -/
def State13.des (S : State13) (i : Ident) (kd : AllKind) (d t : Term) (q : Ref) (ū : List Term)
    (Q : Proc) : State13 :=
  S.put i ⟨.act (.all kd d t (.user q) ū) Q, .run⟩

end StreamLog
