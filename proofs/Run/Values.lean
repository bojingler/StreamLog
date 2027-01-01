/-
Holds the built-ins and the unification of the Rust program against the functions that are proven
(`StreamLog.table_ok`, `StreamLog.unify_spec`).

    lowering builtins 1000 1 > calls.tsv
    lake env lean --run Run/Values.lean calls.tsv

Each line of the file is a call: the name, the inputs, and the completions that the Rust program gave (the
form is described in `experiments/lowering/src/built.rs`). This program computes the completions with
`tableRun` and compares. A line `unify` has two terms and the unifier that the Rust program found. Most general
unifiers differ in the names of variables, so two are the same if each is an instance of the other. What is not proven: this reader, and that the Rust program wrote down what it did.
-/
import StreamLog.Table
import StreamLog.Mgu

open StreamLog

/-- The order of declaration of the constructors that occur: `data d(α) = z | y(int) | x(α, α) | w` and the list of §1.9. -/
def rankOf (g : Sym) : Nat := (["z", "y", "x", "w"].idxOf? g).getD ((["nil", "cons"].idxOf? g).getD 9)

mutual
partial def term : List String → Option (Term × List String)
  | "i" :: n :: rest => do return (.const (.int (← n.toInt?)), rest)
  | "q" :: n :: d :: rest => do return (ratTerm ((← n.toInt?) / ((← d.toInt?) : Rat)), rest)
  | "s" :: n :: rest => do
    let n ← n.toNat?
    let cs ← (rest.take n).mapM (fun s => do return Char.ofNat (← s.toNat?))
    return (.const (.str (String.ofList cs)), rest.drop n)
  | "c" :: g :: n :: rest => do
    let (ts, rest) ← terms (← n.toNat?) rest
    return (if ts.isEmpty then .const (.sym g) else .con g ts, rest)
  | "x" :: n :: rest => do return (.var (← n.toNat?), rest)
  | "v" :: n :: rest => do
    let (ts, rest) ← terms (← n.toNat?) rest
    return (.setv ts, rest)
  | _ => none
partial def terms : Nat → List String → Option (List Term × List String)
  | 0, rest => some ([], rest)
  | n + 1, rest => do
    let (t, rest) ← term rest
    let (ts, rest) ← terms n rest
    return (t :: ts, rest)
end

/-- All terms of a text. -/
partial def allTerms : List String → Option (List Term)
  | [] => some []
  | ws => do
    let (t, rest) ← term ws
    return t :: (← allTerms rest)

def call (line : String) : Option (String × List Term × List (List Term)) := do
  let [name, inputs, results] := line.splitOn "\t" | none
  let inputs ← allTerms (inputs.splitOn " ")
  let k :: results := results.splitOn " " | none
  let k ← k.toNat?
  let outs ← allTerms results
  -- one value for each completion, or none for a test that holds
  let tuples := if outs.isEmpty then List.replicate k [] else outs.map (fun t => [t])
  guard (tuples.length = k)
  return (name, inputs, tuples)

/-- The pairs of a substitution. -/
def pairs : List Term → Option Subst
  | [] => some Subst.empty
  | .var x :: t :: rest => do return (← pairs rest).upd x t
  | _ => none

/-- Whether the Rust program has found a most general unifier, or rightly none. -/
def unifies (line : String) : Option Bool := do
  let [_, terms, found] := line.splitOn "\t" | none
  let [t, u] ← allTerms (terms.splitOn " ") | none
  match unify [t] [u], found with
  | none, found => return found == "none"
  | some _, "none" => return false
  | some θ, found =>
    let ρ ← pairs (← allTerms ((found.splitOn " ").drop 1))
    return (t.vars ++ u.vars).all (fun x => (θ.app x).subst ρ = ρ.app x ∧ (ρ.app x).subst θ = θ.app x)

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines (args.headD "calls.tsv")).toList
  let mut right := 0
  let mut wrong := 0
  let mut some' := 0
  let mut seen : List String := []
  let mut unified := 0
  let mut apart := 0
  for line in lines do
    if line.startsWith "unify" then
      if unifies line = some true then
        if line.endsWith "none" then apart := apart + 1 else unified := unified + 1
      else
        IO.println line; wrong := wrong + 1
      continue
    match call line with
    | none => IO.println s!"not read: {line}"; wrong := wrong + 1
    | some (name, inputs, results) =>
      if seen.head? ≠ some name then seen := name :: seen
      if ¬ (inputs.all (Term.valueB rankOf)) then
        IO.println s!"an input is no value: {line}"; wrong := wrong + 1
      else if tableRun rankOf name inputs = results then
        right := right + 1
        if ¬ results.isEmpty then some' := some' + 1
      else
        IO.println s!"{line}\n  proven: {repr (tableRun rankOf name inputs)}"
        wrong := wrong + 1
  IO.println s!"{seen.length} built-ins, {right} calls the same ({some'} with a completion); {unified} unifiers the same, {apart} times rightly none; {wrong} not"
  return if wrong = 0 ∧ seen.length = 34 then 0 else 1
