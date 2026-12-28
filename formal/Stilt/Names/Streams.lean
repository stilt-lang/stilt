/-!
# When what a program prints is out

A program's stdout may be a pipe that another program reads while it runs. What the program
writes is held until a newline, a flush, a read or its end (program.output-flushing). This file
proves what a reader of the pipe can count on: every line that `print` ended is out when it
returns (`printed`), a question is out before the program waits for the answer (`asked`), and
what is out is always the start of what was written, all of it at the end (`in_order`,
`ended`). What a run writes is a list of characters, and time is outside the model.
-/

namespace Stilt.Names.Streams

/-- What a program does that its stdout sees. -/
inductive Act where
  /-- `io.write(s)`, or `print` with its newline. -/
  | write (s : List Char)
  /-- `io.flush()`. -/
  | flush
  /-- A read of stdin, before it reads. -/
  | read
  deriving DecidableEq, Repr

/-- A stdout: what reached it, and what is held. -/
structure Out where
  sent : List Char := []
  held : List Char := []
  deriving DecidableEq, Repr

def Out.flush (o : Out) : Out := ⟨o.sent ++ o.held, []⟩

/-- A character is held, unless it is a newline, which sends all that is
(program.output-flushing). -/
def Out.put (o : Out) (c : Char) : Out :=
  if c = '\n' then ⟨o.sent ++ o.held ++ [c], []⟩ else ⟨o.sent, o.held ++ [c]⟩

def Out.act (o : Out) : Act → Out
  | .write s => s.foldl Out.put o
  | .flush | .read => o.flush

/-- What was written, sent or not. -/
def Out.written (o : Out) : List Char := o.sent ++ o.held

/-- What an action writes. -/
def Act.text : Act → List Char
  | .write s => s
  | .flush | .read => []

def print (s : List Char) : Act := .write (s ++ ['\n'])

theorem written_put (o : Out) (c : Char) : (o.put c).written = o.written ++ [c] := by
  unfold Out.put Out.written
  split <;> simp

theorem written_act (o : Out) (a : Act) : (o.act a).written = o.written ++ a.text := by
  cases a with
  | write s =>
      simp only [Out.act, Act.text]
      induction s generalizing o with
      | nil => simp
      | cons c s ih => simp [ih, written_put]
  | flush => simp [Out.act, Out.flush, Out.written, Act.text]
  | read => simp [Out.act, Out.flush, Out.written, Act.text]

/-- A stdout after some actions. -/
def run (acts : List Act) : Out := acts.foldl Out.act {}

theorem written_run (acts : List Act) : (run acts).written = acts.flatMap Act.text := by
  have : ∀ o : Out, (acts.foldl Out.act o).written = o.written ++ acts.flatMap Act.text := by
    induction acts with
    | nil => simp
    | cons a acts ih => intro o; simp [ih, written_act]
  simpa [run, Out.written] using this {}

/-- What reached stdout is the start of what the program wrote, in order. -/
theorem in_order (acts : List Act) : (run acts).sent <+: acts.flatMap Act.text :=
  ⟨(run acts).held, written_run acts⟩

/-- Nothing held is a finished line. -/
theorem held_line (acts : List Act) : '\n' ∉ (run acts).held := by
  have put : ∀ (s : List Char) (o : Out), '\n' ∉ o.held → '\n' ∉ (s.foldl Out.put o).held := by
    intro s
    induction s with
    | nil => intro o h; exact h
    | cons c s ih =>
        intro o h
        refine ih _ ?_
        unfold Out.put
        split
        · simp
        · next hc => simpa using ⟨h, Ne.symm hc⟩
  have : ∀ o : Out, '\n' ∉ o.held → '\n' ∉ (acts.foldl Out.act o).held := by
    induction acts with
    | nil => intro o h; exact h
    | cons a acts ih =>
        intro o h
        refine ih _ ?_
        cases a with
        | write s => exact put s o h
        | flush => simp [Out.act, Out.flush]
        | read => simp [Out.act, Out.flush]
  exact this {} (by simp)

/-- When `print` returns, everything written so far is out (program.output-flushing).

Missing from program.output-flushing: stderr, the exit statuses, and an abort, after which how
much was written is unspecified. -/
theorem printed (acts : List Act) (s : List Char) :
    (run (acts ++ [print s])).sent = (acts ++ [print s]).flatMap Act.text := by
  have all := written_run (acts ++ [print s])
  have : (run (acts ++ [print s])).held = [] := by
    simp [run, print, Out.act, Out.put]
  simpa [Out.written, this] using all

/-- So is everything before a read: a program that writes a question and reads the answer has
asked before it waits (program.output-flushing). -/
theorem asked (acts : List Act) : (run (acts ++ [.read])).sent = acts.flatMap Act.text := by
  have := written_run acts
  simpa [run, Out.act, Out.flush, Out.written] using this

/-- And everything is out when the program ends, since its end sends what is held. -/
theorem ended (acts : List Act) : (run acts).flush.sent = acts.flatMap Act.text :=
  written_run acts

/-- Without the flush before a read, the question would wait with the program. -/
example : (run [.write "name? ".toList]).sent = [] ∧
    (run [.write "name? ".toList, .read]).sent = "name? ".toList ∧
    (run [.write "a\nb".toList]).sent = "a\n".toList := by decide

end Stilt.Names.Streams
