import Stilt.Grammar.Commented
import Stilt.Grammar.Parts
import Stilt.Recovery.Report

/-!
# Warnings beside errors

`reports` gives everything that is reported of a file: the syntax error of each of its parts that
has one, and, outside these parts, what each body reports, what is found outside the bodies, and
the comments that hold code.

A body with an error hides its own warnings (errors.phases). `comment_reported` says that it hides
none about a comment, and `outside_reported` that it hides none outside the bodies
(errors.warnings-with-errors): only a part with a syntax error does.
-/

namespace Stilt.Grammar.Reports

open Stilt.Lexical Stilt.Recovery

/-- What is reported of a file, with how many characters come before it. -/
inductive Report where
  /-- The syntax error of a part. -/
  | broken (e : Error)
  /-- W0001, at a comment that holds code (lexical.commented-out-code). -/
  | comment (offset : Nat)
  /-- What a body reports, and what is found outside the bodies. -/
  | checked (d : Diag)

def Report.offset : Report → Nat
  | broken e => e.offset
  | comment o => o
  | checked d => d.pos

/-- Whether a place lies in a part with a syntax error, which runs from its first token to that of
the next part, or to the end of the file (errors.part-reports). -/
def inBroken (cs : Text) : List (Recovery.Part Word) → Nat → Bool
  | [], _ => false
  | p :: ps, i =>
    let stop := match ps with
      | [] => cs.length + 1
      | q :: _ => partStart cs q
    (partErrors cs (p :: ps)).length ≠ (partErrors cs ps).length
        && partStart cs p ≤ i && i < stop
      || inBroken cs ps i

/-- Everything that is reported of a file. `bodies` holds what is found in each body, of which
`Recovery.report` chooses, and `outside` what is found outside them. -/
def reports (cs : Text) (bodies : List (List Diag)) (outside : List Diag) : List Report :=
  (fileErrors cs).map Report.broken
    ++ ((bodies.flatMap Recovery.report ++ outside).map Report.checked
      ++ (codeComments 0 (lex cs).1).map Report.comment).filter
        (!inBroken cs ((textReader cs).read 1) ·.offset)

theorem comment_mem {cs : Text} {bodies : List (List Diag)} {outside : List Diag} {o : Nat} :
    Report.comment o ∈ reports cs bodies outside ↔
      o ∈ codeComments 0 (lex cs).1 ∧ inBroken cs ((textReader cs).read 1) o = false := by
  simp [reports, Report.offset]

/-- **A warning about a comment is reported even inside a body with errors**
(errors.warnings-with-errors): whatever is found in the bodies and outside them, a comment gets its
W0001 exactly when it is an ordinary one that holds code, and lies in no part with a syntax error.
-/
theorem comment_reported {cs : Text} {bodies : List (List Diag)} {outside : List Diag} {o : Nat} :
    Report.comment o ∈ reports cs bodies outside ↔
      (∃ a w b, (lex cs).1 = a ++ .comment w :: b ∧ o = (a.flatMap Piece.text).length
        ∧ (commentKind w).1 = .ordinary ∧ IsCode w)
      ∧ inBroken cs ((textReader cs).read 1) o = false := by
  rw [comment_mem, codeComments_iff]
  simp only [Nat.zero_add]

/-- **What is found outside the bodies is reported, warnings too, whatever the bodies hold**
(errors.warnings-with-errors), but in a part with a syntax error. -/
theorem outside_reported {cs : Text} {bodies : List (List Diag)} {outside : List Diag} {d : Diag}
    (hd : d ∈ outside) (hp : inBroken cs ((textReader cs).read 1) d.pos = false) :
    Report.checked d ∈ reports cs bodies outside := by
  simp only [reports, List.mem_append, List.mem_filter, List.mem_map]
  exact .inr ⟨.inl ⟨d, .inr hd, rfl⟩, by simp [Report.offset, hp]⟩

/-- A part with a syntax error reports nothing else (errors.part-reports). -/
theorem broken_silent {cs : Text} {bodies : List (List Diag)} {outside : List Diag} {r : Report}
    (hr : r ∈ reports cs bodies outside)
    (hp : inBroken cs ((textReader cs).read 1) r.offset = true) :
    ∃ e ∈ fileErrors cs, r = .broken e := by
  rcases List.mem_append.1 hr with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact ⟨e, he, rfl⟩
  · have := (List.mem_filter.1 h).2
    rw [hp] at this
    cases this

/-- A comment in a body whose names are unknown keeps its warning, and the one in the part that
breaks has none (errors.warnings-with-errors). -/
theorem warnings_example :
    let cs := text% "fn f() {\n  // f(x)\n}\nfn g() {\n  // g(x)\n  1 +\n}\n"
    (codeComments 0 (lex cs).1).map (fun o => (o, inBroken cs ((textReader cs).read 1) o))
      = [(11, false), (32, true)] := by decide +kernel

end Stilt.Grammar.Reports
