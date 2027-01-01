/-
Holds runs of the Rust machines against the rules, with the checker that is proven (`StreamLog.trace_checked`).

    lowering schedules conformance .claude/skills 300 1 > schedules.jsonl
    lake build Reader && lake env lean --run Run/Traces.lean schedules.jsonl

Each line of the file is a program in the neutral form (`experiments/lowering/FORMAT.md`) with runs of it: which task took a step
after which, by which rule, with which input; what the run showed; and how it ended. This program reads it and makes of each run the
choices that `checkTrace` asks for. Then `checkTrace` computes the run anew, by the rules, and compares. If it accepts, the trace is one
that the specification allows; the names of the rules in the file only say how many steps a search takes, and prove nothing.

The theorem speaks of programs that satisfy the standing hypotheses of §4, well-typed ones above all. That these do is the judgement of
the Rust checker, which accepted them. Not proven is this reader, too. Of a bulk query the file says nothing: its answers are computed here.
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

def errorOf : List String → Except String Err
  | ["fail"] => return .fail
  | ["closed"] => return .closed
  | ["dropped"] => return .dropped
  | ["aborted"] => return .aborted
  | "poisoned" :: rest => return .poisoned (← errorOf rest)
  | other => throw s!"no error: {other}"

def label (j : Json) : Read Label13 := do
  let error : Read Err := do errorOf (← (← items j "error").toList.mapM (fun e => monadLift e.getStr?))
  let at_ : Read (Nat × Term) := do return (← number ("n " ++ (← text j "channel")), ← term (← field j "value"))
  match ← text j "label" with
  | "out" => do let (c, v) ← at_; return .out c v
  | "in" => do let (c, v) ← at_; return .inp c v
  | "err" => return .err (← error)
  | "caught" => return .caught (← error)
  | other => throw s!"no label: {other}"

def told (j : Json) : Read Told := do
  match (← monadLift j.getArr?).toList with
  | [i, r] => return (← monadLift i.getNat?, ← monadLift r.getStr?, none)
  | [i, r, v] => return (← monadLift i.getNat?, ← monadLift r.getStr?, some (← term v))
  | _ => throw "no step"

/-- A label for a message, with the numbers that the reader gave. -/
def shown : Label13 → String
  | .tau => "τ"
  | .out c v => s!"{c}!{repr v}"
  | .inp c v => s!"{c}?{repr v}"
  | .err e => s!"err({repr e})"
  | .caught e => s!"caught({repr e})"
  | .ok => "✓"
  | .dead => "δ"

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
    let src ← source (← field j "program")
    let mut c : Counts := { programs := 1 }
    for r in ← items j "runs" do
      let steps ← (← items r "steps").toList.mapM told
      let trace ← (← items r "trace").toList.mapM label
      let over ← match ← text r "end" with
        | "ok" => pure End.ok | "dead" => pure .dead
        | other => throw s!"no end: {other}"
      -- Every name that was read has a number below this.
      let low := (← get).size
      let σ := standard src.program src.constructors src.rank src.clauses 5000 6 (okValue src.program.D src.constructors) src.level low
      match choices src.program σ src.main steps with
      | .error why => c := { c with wrong := c.wrong ++ [s!"{id}: {why}"] }
      | .ok chs =>
        if checkTrace src.program σ src.main chs.toList trace over then
          c := c.add { accepted := 1, bulk := if steps.any (fun (_, rule, _) => isBulk rule) then 1 else 0, parallel := if (← text r "machine") == "parallel" then 1 else 0, steps := chs.size, rules := steps.map (fun s => (s.2.1, 1)) }
        else
          let ours := match runsF src.program σ (FState.initial src.main) chs.toList with
            | some (ls, S) => s!"{(ls.filter Label13.visible).map shown} {repr S.endsF}"
            | none => "nothing"
          c := { c with wrong := c.wrong ++ [s!"{id}: {trace.map shown} {repr over}, but by the rules {ours}"] }
    return c
  return (← run #[]).1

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
  return if c.wrong.isEmpty ∧ unread = 0 ∧ c.accepted > 0 then 0 else 1
