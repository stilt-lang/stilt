import Stilt.Check.DeclsAccepted
import Stilt.Run.Program

/-!
# `stilt-model`

Runs a program that the reference interpreter exports (`stilt-ref model`) in the
Lean model, and shows what the run shows as a process: its standard output, what
it writes to standard error and its exit status (program.exit-statuses), which is
2 for a program with errors (program.programs-with-errors). Given a second path, it writes to it
why it doesn't derive that a program without errors is accepted (`Program.underived`), if it
doesn't: `soundness` applies to each of the others. Three programs end
with status 70, which says why: one the model can't decide, whose run runs out of
fuel or gets stuck, or whose models of memory disagree; one the checker accepts
that fails a check of `Program.Accepted` for no known reason
(`Program.disagreements`); and one that isn't the calculus's. A run it declines,
one that raises a value it can't show, ends with status 77, which nothing else
ends with.
-/

open Stilt Run

/-- The deepest nesting a run may reach, far beyond any test's. -/
def fuel : Nat := 1000000

/-- The status by which the model declines a program or a run, which the
conformance runner counts as neither passed nor failed (`just model`). -/
def declined : UInt32 := 77

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | do
    IO.eprintln "usage: stilt-model PROGRAM.json [UNDERIVED]"
    return 2
  let text ← IO.FS.readFile path
  -- program.programs-with-errors: a program with errors ends with status 2, however it ends.
  let erroneous := match Lean.Json.parse text with
    | .ok j => (j.getObjValAs? Bool "erroneous").toOption.getD false
    | .error _ => false
  let parsed := Lean.Json.parse text >>= program
  if let (.ok p, [reasons], false) := (parsed, rest, erroneous) then
    if let some why := p.underived then IO.FS.writeFile reasons (why ++ "\n")
  let result : Except Problem Shown := do
    let json ← (Lean.Json.parse text).mapError Problem.fails
    let p ← parsed.mapError Problem.fails
    -- Each check of `Program.Accepted` that is a computation holds of a program the checker accepts.
    let failed := if erroneous then [] else p.disagreements
    if !failed.isEmpty then
      throw (.fails s!"the program fails these checks of `Program.Accepted`: {", ".intercalate failed}")
    -- std.io: the input the run reads, which the world starts with.
    let input := (json.getObjValAs? String "input").toOption.getD ""
    run p input fuel
  match result with
  | .ok s =>
    IO.print s.stdout
    IO.eprint s.stderr
    return if erroneous then 2 else s.status
  | .error (.declines why) =>
    IO.eprintln s!"stilt-model: declined: {why}"
    return declined
  | .error (.fails why) =>
    IO.eprintln s!"stilt-model: {why}"
    return 70
