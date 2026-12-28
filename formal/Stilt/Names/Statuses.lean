/-!
# What an exit status tells

A script that runs a program sees its exit status and nothing else for sure. This file proves
what it can conclude (program.exit-statuses): from a status other than 2, that the program had no
error and had a `main` (`no_errors`), so an ending of a program with errors is never taken for
one of a good program; and, for a program that never calls `exit`, how it ended (`ended`). A call
of `exit` can give any status, so it can hide both (`exit_hides`).
-/

namespace Stilt.Names.Statuses

/-- How a run of `main` ends. -/
inductive End where
  | returned
  | exit (code : Nat)
  | raised
  | panicked
  /-- A stack overflow, or running out of memory. -/
  | fatal
  /-- A write to an output that is closed. -/
  | closed
  deriving DecidableEq, Repr

/-- The status that an ending gives. -/
def End.status : End → Nat
  | .returned => 0 | .exit c => c | .raised => 1 | .panicked => 101 | .fatal => 134 | .closed => 141

/-- A program as `run` finds it: whether it has an error, and how its `main` ends, if there is
one. -/
structure Program where
  errors : Bool
  main : Option End
  deriving DecidableEq, Repr

/-- The status of `stilt run` (program.exit-statuses). -/
def Program.run (p : Program) : Nat :=
  match p.main with
  | none => 2
  | some e => if p.errors then 2 else e.status

/-- A status other than 2 says that the program had no error and a `main`, and is that of how
its `main` ended (program.exit-statuses). -/
theorem no_errors {p : Program} (h : p.run ≠ 2) :
    p.errors = false ∧ ∃ e, p.main = some e ∧ p.run = e.status := by
  obtain ⟨errors, main⟩ := p
  cases main with
  | none => exact absurd rfl h
  | some e => cases errors with
    | true => exact absurd rfl h
    | false => exact ⟨rfl, e, rfl, rfl⟩

/-- The endings of programs that never call `exit` have different statuses, none of them 2: the
status says which it was (program.exit-statuses). -/
theorem ended {d e : End} (hd : ∀ c, d ≠ .exit c) (he : ∀ c, e ≠ .exit c)
    (h : d.status = e.status) : d = e ∧ d.status ≠ 2 := by
  cases d <;> cases e <;> simp_all [End.status]

/-- `exit(2)` looks like a program with errors, and `exit(101)` like a panic. -/
theorem exit_hides :
    (Program.mk false (some (.exit 2))).run = (Program.mk true (some .returned)).run ∧
      (End.exit 101).status = End.panicked.status := by decide

end Stilt.Names.Statuses
