/-
Holds the Rust checker against the one that is proven (`StreamLog.Written.checked`).

    lowering checked conformance .claude/skills 1000 1 > checked.jsonl
    lake build Reader && lake env lean --run Run/Checked.lean checked.jsonl

Each line of the file is a program in the neutral form (`experiments/lowering/FORMAT.md`) with the verdict of the Rust checker. If `checked` says yes, the
program is well-formed and well-typed by the rules of the specification, as far as they are written down in `Typing.lean` (`Written.standing`, `Written.start_ok`).
So no program that Rust accepts should be missing here. The other way round, the specification refuses programs for reasons that no theorem needs, such as an
instance that nothing determines (§2.7); these are counted with the reason that Rust gives.
-/
import Reader

open StreamLog
open Lean (Json)

structure Judged where
  id : String
  /-- why Rust refuses it, or nothing -/
  refused : String
  /-- whether it is well-typed, and if not, where not -/
  well : Bool
  why : String

def line (l : String) : Except String Judged := do
  let j ← Json.parse l
  let id ← j.getObjValAs? String "id"
  let refused ← j.getObjValAs? String "refused"
  let (W, _) ← (source (← j.getObjVal? "program") (j.getObjVal? "instances").toOption).run #[]
  let well := W.checked
  return { id, refused, well, why := if well then "" else whyNotChecked W }

def main (args : List String) : IO UInt32 := do
  let mut all : Array Judged := #[]
  let mut unread : List (String × Nat) := []
  for l in ← IO.FS.lines (args.headD "checked.jsonl") do
    match line l with
    | .error e => unread := (e, (unread.lookup e).getD 0 + 1) :: unread.filter (fun p => p.1 != e)
    | .ok d => all := all.push d
  for (e, n) in unread do IO.println s!"{n} not read: {e}"
  let accepted := all.filter (fun d => d.refused.isEmpty)
  let missing := accepted.filter (fun d => !d.well)
  for d in missing do IO.println s!"{d.id}: accepted by Rust, and not found to be well-typed: {d.why}"
  let more := all.filter (fun d => !d.refused.isEmpty && d.well)
  for k in (more.map Judged.refused).toList.eraseDups do
    let those := more.filter (fun d => d.refused == k)
    IO.println s!"{those.size} refused by Rust, though well-typed, as {(those[0]?.map Judged.id).getD ""}: {k}"
  IO.println s!"{all.size} programs: {accepted.size} accepted by Rust, and {accepted.size - missing.size} of them proven to be well-typed; {all.size - accepted.size} refused, and {more.size} of them well-typed"
  return if missing.isEmpty then 0 else 1
