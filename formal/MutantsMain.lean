import Stilt.Check.DeclsAccepted
import Stilt.Run.Program

/-!
# Judging programs with a mistake

Reads programs as the reference interpreter exports them, one on each line of the standard input,
and answers each with a line: `derived` when the model derives that the program is accepted
(`Program.check`), and `refused`, a tab and the reason when it doesn't. `just formal-mutants` gives it
programs of the conformance suite with one fault in each (tools/runner/mutants), so a program that it
derives has a fault that no rule of the model sees, or none after all. A line that holds no program
of the calculus is `unread`: its fault is in the JSON, and says nothing of the rules.
-/

open Stilt Run

/-- The answer to one program. -/
def answer (text : String) : String :=
  match Lean.Json.parse text >>= program with
  | .error why => s!"unread\t{why}"
  | .ok p =>
    match p.check with
    | .ok _ => "derived"
    | .error why => s!"refused\t{why}"

def main : IO UInt32 := do
  let programs ← IO.getStdin
  let answers ← IO.getStdout
  repeat
    let line ← programs.getLine
    if line.isEmpty then break
    answers.putStrLn ((answer line.trimAscii.toString).replace "\n" " ")
    answers.flush
  return 0
