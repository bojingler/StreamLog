/-
Holds runs of the Rust machines against the rules, with the checker that is proven (`StreamLog.Written.trace_checked`).

    lowering schedules conformance .claude/skills 300 1 > schedules.jsonl
    lake build Reader && lake env lean --run Run/Traces.lean schedules.jsonl

Each line of the file is a program in the neutral form (`experiments/lowering/FORMAT.md`) with runs of it: which task took a step
after which, by which rule, with which input; what the run showed; and how it ended. This program reads it and makes of each run the
choices that `checkTrace` asks for. Then `checkTrace` computes the run anew, by the rules, and compares. If it accepts, the trace is one
that the specification allows; the names of the rules in the file only say how many steps a search takes, and prove nothing.

The theorem speaks of well-formed and well-typed programs. Whether one is, `Written.checked` says, and that is proven, too; runs of other
programs are not counted. Not proven is this reader. Of a bulk query the file says nothing: its answers are computed here.
-/
import Reader

open StreamLog
open Lean (Json)

/-- A step as the file gives it: the task, the name of the rule, and the value of an input. -/
abbrev Told := Nat × String × Option Term

/-- The rules with which a search ends. -/
def endsSearch (rule : String) : Bool :=
  rule ∈ ["R-ONCE-YES", "R-ONCE-NO", "R-IF-YES", "R-IF-NO", "R-ALL-DONE", "R-ALL-FAIL"]

def isBulk (rule : String) : Bool := rule.startsWith "R-TAB" || rule.startsWith "R-GPU"

/-- The choices of a run, each tried in its state. -/
def choices (P : Program) (σ : Setting) (P₀ : Proc) (told : List Told) : Except String (Array Choice) := do
  let mut S := FState.initial P₀
  let mut all : Array Choice := #[]
  let mut n := 0
  for (i, rule, input) in told do
    n := n + 1
    let ch : Choice := { task := i, gone := rule == "R-SEND-GONE", input }
    let mut steps := if endsSearch rule then 100000 else 1
    while steps > 0 do
      steps := steps - 1
      match stepF P σ S ch with
      | none => throw s!"step {n}, {rule} of task {i}: no rule allows it"
      | some (_, S') => S := S'; all := all.push ch
      if endsSearch rule then
        match S.T.lookup i with
        | some ⟨_, .srch _ _⟩ => pure ()
        | _ => steps := 0
  return all

def told (j : Json) : Read Told := do
  match (← monadLift j.getArr?).toList with
  | [i, r] => return (← monadLift i.getNat?, ← monadLift r.getStr?, none)
  | [i, r, v] => return (← monadLift i.getNat?, ← monadLift r.getStr?, some (← term v))
  | _ => throw "no step"

structure Counts where
  programs : Nat := 0
  accepted : Nat := 0
  parallel : Nat := 0
  steps : Nat := 0
  bulk : Nat := 0
  rules : List (String × Nat) := []
  wrong : List String := []

def Counts.add (c : Counts) (d : Counts) : Counts where
  programs := c.programs + d.programs
  accepted := c.accepted + d.accepted
  parallel := c.parallel + d.parallel
  steps := c.steps + d.steps
  bulk := c.bulk + d.bulk
  rules := d.rules.foldl (fun l (r, n) => (r, n + (l.lookup r).getD 0) :: l.filter (fun q => q.1 != r)) c.rules
  wrong := c.wrong ++ d.wrong

def line (l : String) : Except String Counts := do
  let j ← Json.parse l
  let id ← j.getObjValAs? String "id"
  let run : Read Counts := do
    let src ← source (← field j "program") (j.getObjVal? "instances").toOption
    let mut c : Counts := { programs := 1 }
    if !src.checked then
      return { c with wrong := [s!"{id}: not found to be well-typed: {whyNotChecked src}"] }
    for r in ← items j "runs" do
      let steps ← (← items r "steps").toList.mapM told
      let trace ← (← items r "trace").toList.mapM label
      let over ← ending r
      -- Every name that was read has a number below this.
      let low := (← get).size
      let σ := src.setting 5000 6 low
      match choices src.program σ src.start steps with
      | .error why => c := { c with wrong := c.wrong ++ [s!"{id}: {why}"] }
      | .ok chs =>
        if checkTrace src.program σ src.start chs.toList trace over then
          c := c.add { accepted := 1, bulk := if steps.any (fun (_, rule, _) => isBulk rule) then 1 else 0, parallel := if (← text r "machine") == "parallel" then 1 else 0, steps := chs.size, rules := steps.map (fun s => (s.2.1, 1)) }
        else
          let ours := match runsF src.program σ (FState.initial src.start) chs.toList with
            | some (ls, S) => s!"{(ls.filter Label13.visible).map shown} {repr (S.endsF src.program.D)}"
            | none => "nothing"
          c := { c with wrong := c.wrong ++ [s!"{id}: {trace.map shown} {repr over}, but by the rules {ours}"] }
    return c
  return (← run #[]).1

/-- The rules of §3.3 to §3.6 as a run names them. The steps of a search (R-SEARCH, R-ALL-ANS) are counted with the rule that ends it, R-ERROR under the
rule that raised the error, and R-HALT is the end of the run. -/
def everyRule : List String :=
  ["R-ALL-DONE", "R-ALL-FAIL", "R-BIND", "R-END", "R-EXISTS", "R-GPU-ALL", "R-GPU-FAIL", "R-GROUP", "R-IF-NO", "R-IF-YES", "R-IN", "R-KILL", "R-NEWC",
   "R-NEWF", "R-ON-EMPTY", "R-ON-END", "R-ON-ERR", "R-ON-IN", "R-ON-RECV", "R-ONCE-NO", "R-ONCE-YES", "R-OUT", "R-PAR", "R-PROC", "R-QUERY", "R-RECV",
   "R-RECV-EMPTY", "R-RECV-END", "R-SEND", "R-SEND-BLK", "R-SEND-GONE", "R-SPAWN", "R-TAB-ALL", "R-TAB-FAIL", "R-UNIFY", "R-UNIFY-FAIL", "R-WAIT-ERR",
   "R-WAIT-READY", "R-WAIT-SUSP", "R-WAKE"]

/-- With `--every-rule` the runs have to use every rule of the specification, or the comparison says nothing about those left out. -/
def main (args : List String) : IO UInt32 := do
  let mut c : Counts := {}
  let mut unread := 0
  for l in ← IO.FS.lines (args.headD "schedules.jsonl") do
    match line l with
    | .error e => IO.println s!"not read: {e}: {l.take 200}"; unread := unread + 1
    | .ok d =>
      for w in d.wrong do IO.println w
      c := c.add d
  let rules := (c.rules.map Prod.fst).mergeSort (· ≤ ·)
  IO.println s!"{c.programs} programs: {c.accepted} runs accepted, {c.parallel} of them by the parallel runtime, with {c.steps} steps; {c.wrong.length} refused; {c.bulk} of the accepted with a bulk query; {unread} lines not read"
  IO.println s!"rules: {", ".intercalate (rules.map (fun r => s!"{r} {(c.rules.lookup r).getD 0}"))}"
  let unused := if args.contains "--every-rule" then everyRule.filter (fun r => !rules.contains r) else []
  if !unused.isEmpty then IO.println s!"no run uses {", ".intercalate unused}"
  return if c.wrong.isEmpty ∧ unread = 0 ∧ c.accepted > 0 ∧ unused.isEmpty then 0 else 1
