import Stilt.Names.Numbers
import Stilt.Show

/-!
# The report of a panic

A panic ends a program with two lines on stderr (program.panic-report). A tool that ran the
program finds the kind of the panic and its place there, so this file proves that it can:

- a panic's message is quoted (program.panic-detail), so its detail is one line whatever the
  message holds (`quoted_line`);
- so the report is the last two lines of stderr (`last_two`), since it starts on a line of its own
  where the program left one open (`needs_newline`);
- the two lines give back the kind, the detail, the path, the line and the column
  (`read_back`), whatever the path holds but a newline.
-/

namespace Stilt.Names.Report

open Version (digit? digits digits_spec number_digits)

/-- What the report of a panic holds. -/
structure Panic where
  kind : List Char
  detail : List Char
  path : List Char
  line : Nat
  col : Nat
  deriving DecidableEq, Repr

/-- A panic whose kind is a word, and whose detail and path hold no newline. -/
structure Panic.Ok (p : Panic) : Prop where
  kind : ':' ∉ p.kind ∧ '\n' ∉ p.kind
  detail : '\n' ∉ p.detail
  path : '\n' ∉ p.path

/-- `panic: <kind>: <detail>`. -/
def Panic.first (p : Panic) : List Char := "panic: ".toList ++ (p.kind ++ ':' :: ' ' :: p.detail)

/-- `  at <path>:<line>:<col>`. -/
def Panic.second (p : Panic) : List Char :=
  "  at ".toList ++ (p.path ++ ':' :: (digits p.line ++ ':' :: digits p.col))

/-- The two lines that a panic writes. -/
def Panic.text (p : Panic) : List Char := p.first ++ '\n' :: (p.second ++ ['\n'])

/-- A text's lines: what each newline ends, and what follows the last. -/
def lines : List Char → List (List Char)
  | [] => [[]]
  | c :: s =>
      if c = '\n' then [] :: lines s
      else match lines s with
        | l :: ls => (c :: l) :: ls
        | [] => [[c]]

theorem lines_ne_nil (s : List Char) : lines s ≠ [] := by
  cases s with
  | nil => simp [lines]
  | cons c s =>
      unfold lines
      split
      · simp
      · split <;> simp

theorem lines_append (a b : List Char) : lines (a ++ '\n' :: b) = lines a ++ lines b := by
  induction a with
  | nil => simp [lines]
  | cons c a ih =>
      simp only [List.cons_append, lines]
      rw [ih]
      split
      · simp
      · cases h : lines a with
        | nil => exact absurd h (lines_ne_nil a)
        | cons l ls => simp

theorem lines_one {a : List Char} (h : '\n' ∉ a) : lines a = [a] := by
  induction a with
  | nil => rfl
  | cons c a ih =>
      simp only [List.mem_cons, not_or] at h
      simp [lines, ih h.2, Ne.symm h.1]

/-! ## The detail is one line -/

theorem hexDigit_line {d : Nat} (h : d < 16) : hexDigit d ≠ '\n' := by
  have : ∀ d : Fin 16, hexDigit d.1 ≠ '\n' := by decide
  exact this ⟨d, h⟩

theorem hex_line (n : Nat) : '\n' ∉ (hex n).toList := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
      unfold hex
      split
      · next h => simpa using Ne.symm (hexDigit_line h)
      · next h =>
          simp only [String.toList_append, List.mem_append, not_or]
          exact ⟨ih _ (by omega), by
            simpa using Ne.symm (hexDigit_line (Nat.mod_lt n (by decide : 0 < 16)))⟩

theorem escapeChar_line (c : Char) : '\n' ∉ (escapeChar c).toList := by
  unfold escapeChar
  repeat' split
  all_goals first
    | decide
    | (simp only [String.toList_append, List.mem_append, not_or]
       exact ⟨⟨by decide, hex_line _⟩, by decide⟩)
    | (next h _ _ _ _ => simpa using Ne.symm h)

/-- A quoted text is one line, and isn't empty, whatever the message holds: `panic` and `expect`
write theirs so (program.panic-detail).

Missing from program.panic-detail: that the text of every other detail, which each
implementation words, is one line. -/
theorem quoted_line (s : String) : '\n' ∉ (quoted s).toList ∧ (quoted s).toList ≠ [] := by
  refine ⟨?_, by simp [quoted]⟩
  simp only [quoted, String.toList_append, String.toList_join, List.mem_append, List.mem_flatMap,
    List.mem_map, not_or, not_exists, not_and]
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  rintro t ⟨c, _, rfl⟩
  exact escapeChar_line c

/-! ## The last two lines -/

theorem digits_chars (n : Nat) : ':' ∉ digits n ∧ '\n' ∉ digits n := by
  have h := (digits_spec n).2.1
  constructor <;> (intro hc; obtain ⟨d, hd⟩ := h _ hc; simp [digit?] at hd)

theorem first_line {p : Panic} (ok : p.Ok) : '\n' ∉ p.first := by
  simp only [Panic.first, List.mem_append, List.mem_cons, not_or]
  exact ⟨by decide, ok.kind.2, by decide, by decide, ok.detail⟩

theorem second_line {p : Panic} (ok : p.Ok) : '\n' ∉ p.second := by
  simp only [Panic.second, List.mem_append, List.mem_cons, not_or]
  exact ⟨by decide, ok.path, by decide, (digits_chars _).2, by decide, (digits_chars _).2⟩

/-- Whether what the program wrote to stderr leaves a line open. -/
def leavesOpen (before : List Char) : Bool :=
  match before.getLast? with
  | none => false
  | some c => c != '\n'

/-- What a panic writes after `before`: the two lines, on lines of their own. -/
def Panic.report (p : Panic) (before : List Char) : List Char :=
  if leavesOpen before then '\n' :: p.text else p.text

/-- The report is the last two lines of stderr, whatever the program wrote there before it
(program.panic-report).

Missing from program.panic-report: the exit status, and what C code or another process writes to
the same stream. -/
theorem last_two {p : Panic} (ok : p.Ok) (before : List Char) :
    ∃ l, lines (before ++ p.report before) = l ++ [p.first, p.second, []] := by
  have two : lines p.text = [p.first, p.second, []] := by
    rw [Panic.text, lines_append, lines_append, lines_one (first_line ok),
      lines_one (second_line ok)]
    rfl
  rcases List.eq_nil_or_concat before with rfl | ⟨b, c, rfl⟩
  · exact ⟨[], by simpa [Panic.report, leavesOpen] using two⟩
  · rw [List.concat_eq_append]
    by_cases hc : c = '\n'
    · subst hc
      have ended : p.report (b ++ ['\n']) = p.text := by simp [Panic.report, leavesOpen]
      exact ⟨lines b, by
        rw [ended, List.append_assoc, List.singleton_append, lines_append, two]⟩
    · have left : p.report (b ++ [c]) = '\n' :: p.text := by simp [Panic.report, leavesOpen, hc]
      exact ⟨lines (b ++ [c]), by rw [left, lines_append, two]⟩

/-- The newline is needed: after `io.ewrite("x")`, the two lines alone would make the line before
the last `xpanic: explicit: ""`, and no line of stderr would start with `panic:`. A newline before
every report would do too, and leave an empty line after a text that ended its own. -/
theorem needs_newline :
    let p : Panic := ⟨"explicit".toList, (quoted "").toList, "main.lt".toList, 3, 3⟩
    lines ("x".toList ++ p.text) =
        ["xpanic: explicit: \"\"".toList, "  at main.lt:3:3".toList, []] ∧
      lines ("x".toList ++ p.report "x".toList) = ["x".toList, p.first, p.second, []] ∧
      lines ("x\n".toList ++ p.report "x\n".toList) = ["x".toList, p.first, p.second, []] := by
  decide +kernel

/-! ## Reading it back -/

/-- A text up to its first `c` and the rest are what the whole gives. -/
theorem split_first {c : Char} {a a' b b' : List Char} (h : c ∉ a) (h' : c ∉ a')
    (e : a ++ c :: b = a' ++ c :: b') : a = a' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
      cases a' with
      | nil => simpa using e
      | cons d a' => simp at e h'; exact absurd e.1 h'.1
  | cons d a ih =>
      cases a' with
      | nil => simp at e h; exact absurd e.1.symm h.1
      | cons d' a' =>
          simp only [List.cons_append, List.cons.injEq] at e
          simp only [List.mem_cons, not_or] at h h'
          obtain ⟨rfl, rfl⟩ := ih h.2 h'.2 e.2
          exact ⟨by rw [e.1], rfl⟩

/-- So are a text from its last `c` and what is before it. -/
theorem split_last {c : Char} {a a' b b' : List Char} (h : c ∉ b) (h' : c ∉ b')
    (e : a ++ c :: b = a' ++ c :: b') : a = a' ∧ b = b' := by
  have := congrArg List.reverse e
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    at this
  obtain ⟨hb, ha⟩ := split_first (by simpa using h) (by simpa using h') this
  exact ⟨List.reverse_inj.mp ha, List.reverse_inj.mp hb⟩

theorem digits_injective {m n : Nat} (h : digits m = digits n) : m = n := by
  have := number_digits m
  rw [h, number_digits] at this
  exact (Option.some.inj this).symm

/-- Two panics that write the same report are the same: a reader finds the kind, the detail and
the place in the two lines, even where the path or the detail holds a `:`
(program.panic-report). -/
theorem read_back {p q : Panic} (hp : p.Ok) (hq : q.Ok) (h : p.text = q.text) : p = q := by
  obtain ⟨h₁, h₂⟩ := split_first (first_line hp) (first_line hq) h
  have h₂ := List.append_cancel_right h₂
  have h₁ := List.append_cancel_left h₁
  have h₂ := List.append_cancel_left h₂
  obtain ⟨hk, hd⟩ := split_first hp.kind.1 hq.kind.1 h₁
  rw [← List.cons_append, ← List.append_assoc, ← List.cons_append, ← List.append_assoc] at h₂
  obtain ⟨hl, hc⟩ := split_last (digits_chars _).1 (digits_chars _).1 h₂
  obtain ⟨hpath, hline⟩ := split_last (digits_chars _).1 (digits_chars _).1 hl
  have hline := digits_injective hline
  have hcol := digits_injective hc
  cases p; cases q
  simp only [List.cons.injEq, true_and] at hd
  simp only [Panic.mk.injEq]
  exact ⟨hk, hd, hpath, hline, hcol⟩

/-- A path with a `:` and a detail with one are read back too, and a detail with a newline
wouldn't be one line. -/
example :
    let p : Panic := ⟨"unwrap".toList, (quoted "a: b").toList, "a:1.lt".toList, 12, 7⟩
    p.text = "panic: unwrap: \"a: b\"\n  at a:1.lt:12:7\n".toList := by decide +kernel

end Stilt.Names.Report
