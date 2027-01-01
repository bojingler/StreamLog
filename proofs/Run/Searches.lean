/-
Holds the searches of the Rust reference machine against the search that is proven (`StreamLog.search_correct`).

    lowering searches conformance .claude/skills 300 1 > searches.jsonl
    lake build Reader && lake env lean --run Run/Searches.lean searches.jsonl

Each line of the file is a program in the neutral form (`experiments/lowering/FORMAT.md`) with queries that its tasks ask, and
for each query the answers of the Rust machine in their order. This program reads the pure part, runs `search`, and compares:
the same answers, as often and in the same order, and an end where the other has one.

The theorem speaks of well-typed, stratified programs. That these are is the judgement of the Rust checker, which accepted them.
Not proven is this reader, too, and that the Rust program wrote down what it did.
-/
import Reader

open StreamLog
open Lean (Json)

structure Counts where
  programs : Nat := 0
  ended : Nat := 0
  open' : Nat := 0
  answers : Nat := 0
  wrong : Nat := 0
  unread : Nat := 0

def line (l : String) : Except String (String × Nat × Nat × Nat × List String) := do
  let j ← Json.parse l
  let id ← j.getObjValAs? String "id"
  let run : Read (Nat × Nat × Nat × List String) := do
    let prog ← field j "program"
    let src ← source prog
    let mut (ended, still, answers, wrong) := (0, 0, 0, [])
    for s in ← items j "searches" do
      let (p, ū) ← query (← field s "query")
      let theirs ← (← items s "answers").toList.mapM (fun a => do (← monadLift a.getArr?).toList.mapM term)
      let over ← monadLift ((← field s "ended").getBool?)
      let steps ← monadLift ((← field s "steps").getNat?)
      -- As many steps as the other took; where it has not ended, only until there are as many answers.
      let found := search src.program src.clauses (steps + 3000) 6 (fun Y => !over && Y.length ≥ theirs.length) p ū
      match found with
      | some (Ξ, Y) =>
        let ours := Y.map (fun η => Term.substL η ū)
        if ours = theirs ∧ (over → Ξ.isEmpty) then
          answers := answers + theirs.length
          if over then ended := ended + 1 else still := still + 1
        else wrong := s!"{repr p} {repr ū}: theirs {repr theirs}, proven {repr ours}" :: wrong
      | none => wrong := s!"{repr p} {repr ū}: theirs {theirs.length} answers in {steps} steps, and not found" :: wrong
    return (ended, still, answers, wrong)
  let ((ended, still, answers, wrong), _) ← run #[]
  return (id, ended, still, answers, wrong)

def main (args : List String) : IO UInt32 := do
  let mut c : Counts := {}
  for l in ← IO.FS.lines (args.headD "searches.jsonl") do
    match line l with
    | .error e => IO.println s!"not read: {e}: {l.take 200}"; c := { c with unread := c.unread + 1 }
    | .ok (id, ended, still, answers, wrong) =>
      for w in wrong do IO.println s!"{id}: {w}"
      c := { c with programs := c.programs + 1, ended := c.ended + ended, open' := c.open' + still,
                    answers := c.answers + answers, wrong := c.wrong + wrong.length }
  IO.println s!"{c.programs} programs: {c.ended} searches to their end and {c.open'} begun, {c.answers} answers the same and in the same order; {c.wrong} searches different; {c.unread} lines not read"
  return if c.wrong = 0 ∧ c.unread = 0 ∧ c.programs > 0 then 0 else 1
