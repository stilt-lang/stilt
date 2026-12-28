import Stilt.Recovery.Reached
import Stilt.Recovery.Property
import Stilt.Recovery.OneForEach

/-!
# What `run` leaves of a program, and what an example gives

`command` is `stilt run` as the process that ran it sees it: what it wrote on its standard output
and its standard error, and its exit status. A program that has errors runs, with a panic in place
of each body that has one. `run_with_errors` proves what its output can be trusted for: it holds
nothing but what the program printed, which the corrected program prints too, first, and the status
is 2 however the run ended, so no script takes it for a good run. `run_without_errors` proves that a
program without errors is run as it is written.

`example_ends` is about the doc examples that `stilt test` runs: one that checks gives a verdict.
-/

namespace Stilt.Programs

open Stilt.Recovery

variable {τ : Type} {F : Frames τ}

/-- What a process leaves: its standard output, its standard error and its exit status. -/
structure Left where
  out : String
  err : String
  status : Nat
  deriving DecidableEq, Repr

/-- The report of a run's end: of an error that escapes `main`, of a panic (program.panic-report),
and of a raise after a `resume`. -/
structure Reports where
  error : Value → String
  panic : PanicKind → String
  late : String

/-- A report on a line of its own, after what was written before it. -/
def onItsLine (before report : String) : String :=
  if before.isEmpty || before.endsWith "\n" then before ++ report else before ++ "\n" ++ report

theorem onItsLine_starts (before report : String) : ∃ t, onItsLine before report = before ++ t := by
  unfold onItsLine
  split
  · exact ⟨_, rfl⟩
  · exact ⟨"\n" ++ report, by rw [String.append_assoc]⟩

/-- What a run of `main` leaves, after `first` on its standard error (program.exit-statuses). -/
def left (R : Reports) (first : String) : Outcome (τ × World) Value → Option Left
  | .done _ s => some ⟨s.2.out, first ++ s.2.err, 0⟩
  | .raised e s => some ⟨s.2.out, onItsLine (first ++ s.2.err) (R.error e), 1⟩
  | .panicked k s => some ⟨s.2.out, onItsLine (first ++ s.2.err) (R.panic k), 101⟩
  | .ended .raisedAfterResume s => some ⟨s.2.out, onItsLine (first ++ s.2.err) R.late, 134⟩
  | _ => none

/-- `stilt run`: `diagnostics` is what `check` reports of a program with errors, and nothing of one
without. The program with errors is run with its bodies that have one replaced, and its status
is 2. -/
noncomputable def command (F : Frames τ) (R : Reports) (p : Program) (diagnostics : Option String)
    (init : τ × World) (n : Nat) : Option Left :=
  match diagnostics with
  | none => left R "" (p.run F.withWorld init n)
  | some ds =>
    (left R ds ((withErrors (faulty p) p).run F.withWorld init n)).map ({ · with status := 2 })

/-- What a run leaves holds the output of the world that it ends in, and its standard error after
what was written before it. -/
theorem left_output {R : Reports} {first : String} {o : Outcome (τ × World) Value} {l : Left}
    (h : left R first o = some l) :
    o ≠ .outOfFuel ∧ ∃ x, o.output = some x ∧ x.out = l.out ∧ ∃ t, l.err = first ++ x.err ++ t := by
  unfold left at h
  split at h <;> cases h
  · exact ⟨nofun, _, rfl, rfl, "", by rw [String.append_empty]; rfl⟩
  · exact ⟨nofun, _, rfl, rfl, onItsLine_starts _ _⟩
  · exact ⟨nofun, _, rfl, rfl, onItsLine_starts _ _⟩
  · exact ⟨nofun, _, rfl, rfl, onItsLine_starts _ _⟩

/-- **A program that has errors runs up to them** (program.programs-with-errors): its exit status is
2, its standard error begins with the diagnostics, and its standard output holds nothing but what
the corrected program `q` prints first, or all of it when the run reaches no body with an error.

Missing from program.programs-with-errors: a body without an error of its own that meets the error
type, an error in the body of `main` itself or of a constant, and holes. -/
theorem run_with_errors {R : Reports} {p q : Program} (hq : Corrects q p) {ds : String}
    {init : τ × World} {n m : Nat} {l l' : Left} (hl : command F R p (some ds) init n = some l)
    (hm : n ≤ m) (hl' : command F R q none init m = some l') :
    l.status = 2 ∧ (∃ t, l.err = ds ++ t) ∧ (∃ t, l'.out = l.out ++ t) ∧
      (ReachesNone (faulty p) p F.withWorld init n → l'.out = l.out) := by
  obtain ⟨l₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨hf, x, hx, hout, t, herr⟩ := left_output h₀
  obtain ⟨_, y, hy, hout', _⟩ := left_output hl'
  refine ⟨rfl, ⟨x.err ++ t, by simpa [String.append_assoc] using herr⟩, ?_, fun h => ?_⟩
  · by_cases h : ReachesNone (faulty p) p F.withWorld init n
    · have := runs_as_corrected hq h (Nat.le_refl n)
      rw [this] at hx hf
      rw [Program.run_mono hm hf, hx] at hy
      cases hy
      exact ⟨"", by simp [← hout', hout]⟩
    · have := stops_at_an_error hq h hf hm
      revert this hx
      cases (withErrors (faulty p) p).run F.withWorld init n with
      | ended why s =>
        rintro ⟨⟩ ⟨_, h⟩
        obtain ⟨t, _, h, _⟩ := h.output hy
        exact ⟨t, by rw [← hout', h, ← hout]; rfl⟩
      | stuck => exact fun h => nomatch h
      | outOfFuel => exact fun h => nomatch h
      | done | raised | jumped | performed => exact fun _ h => h.elim
  · have := runs_as_corrected hq h (Nat.le_refl n)
    rw [this] at hx hf
    rw [Program.run_mono hm hf, hx] at hy
    cases hy
    exact hout'.symm.trans hout

/-- **A program without errors is run as it is written**: no body is replaced, so `run` leaves what
its own run does, whatever its warnings (program.programs-with-errors). -/
theorem run_without_errors {p : Program} (hp : p.WellTyped) (f : Name) : faulty p f = false := by
  simp only [faulty, decide_eq_false_iff_not, not_exists, not_and, Classical.not_not]
  exact fun d hd => hp.typedIn.fns d (Decls.mem_of_fn? hd)

/-! ## A file with a syntax error -/

/-- The functions that the parts which break declare, when `declares` gives those of a part. -/
def brokenBy (declares : List Token → List Name) (ps : List Part) (f : Name) : Bool :=
  ps.any fun p => p.breaks.isSome && (declares p.tokens).contains f

/-- **A `}` left out stops nothing but its own declaration** (program.syntax-errors-at-run). In a
file read in parts, the functions with an error are those of the declarations whose brackets don't
balance, so the declaration after one that leaves a `}` out runs: a run that calls none of
the broken ones is the run of the program as if they had no error.

Missing from program.syntax-errors-at-run: constants and tests, and the names that a part leaves
with the error type. -/
theorem runs_past_a_syntax_error {last : Nat} {ds : List Written} (h : Good last ds) (hds : ds ≠ [])
    (declares : List Token → List Name) :
    let B := brokenBy declares ((readerOf last ds).read (startOf last ds))
    (∀ f, B f = true ↔ ∃ d ∈ ds, d.closed = false ∧ f ∈ declares d.tokens) ∧
      ∀ {σ : Type} {p : Program} {M : Memory σ} {init : σ} {n m : Nat},
        ReachesNone B p M init n → n ≤ m → (withErrors B p).run M init m = p.run M init m := by
  refine ⟨fun f => ?_, fun h hm => withErrors_frame h hm⟩
  have hv := one_for_each h hds
  have key : ∀ ps : List Part, brokenBy declares ps f =
      (ps.map Part.view).any fun v => v.2 && (declares v.1).contains f := by
    intro ps
    rw [brokenBy, List.any_map]
    rfl
  rw [key, hv]
  simp

/-! ## Doc examples -/

/-- What the checker asks of a doc example (program.doc-examples): a `bool`, checked as the body of
a test of its module, with no type parameter in scope and an error that implements `Show`. Its row
may hold `io`, and neither `async` nor an effect.

Missing from program.doc-examples: `async`, which the calculus has no label for, `exit`, and that
an example is exempt from `without`. -/
structure ExampleChecks (D : Decls) (row : Row) (e : Expr) : Prop where
  shown : ∀ E, row.raise = some E → D.Implements .closed .show E
  closed : row.vars = [] ∧ row.effects = [] ∧ row.resume = none
  typed : ∃ σ, HasType D .closed [] (Effects.body row .bool) e σ ∧ Fits σ .bool

/-- **A doc example that checks passes or fails** (program.doc-examples): from any world, it gives
`true` and passes, or it gives `false`, raises an error that can be shown or panics, and fails, or
a handler in it raises after its `resume`, and the program ends (handlers.raise-after-resume). It
never gets stuck, and never performs an operation that nothing handles. -/
theorem example_ends {D : Decls} (hD : D.Typed) {row : Row} {e : Expr} (he : ExampleChecks D row e)
    {w : World} (hw : World.Typed D w) (n : Nat) :
    let o := (eval D Copy.memory n e ([], w)).leaveBody
    o = .outOfFuel ∨ (∃ s, o = .ended .raisedAfterResume s) ∨ (∃ v, verdict? o = some v) ∧
      ∀ x s, o = .raised x s → ∃ E, row.raise = some E ∧ D.Implements .closed .show E ∧
        Value.Typed D x E.sem := by
  obtain ⟨σ, ht, hfit⟩ := he.typed
  have h := hD.sound n ht REnv.respects_closed []
  rw [Expr.substRows_nil] at h
  have ho := h ([], w) ⟨.nil, hw⟩
  dsimp only
  have ofBool : ∀ {v : Value} {s : Copy.State}, Value.Typed D v .bool →
      ∃ k, verdict? (.done v s) = some k := by
    intro v s hv
    obtain ⟨b, rfl⟩ := hv.bool_inv
    cases b <;> exact ⟨_, rfl⟩
  revert ho
  cases eval D Copy.memory n e ([], w) with
  | done v _ =>
    exact fun ⟨hv, _⟩ => .inr (.inr ⟨ofBool (hv.fits (hfit.close _)), fun _ _ h => nomatch h⟩)
  | raised x _ =>
    intro ⟨⟨F, hF, hx⟩, _⟩
    refine .inr (.inr ⟨⟨_, rfl⟩, ?_⟩)
    rintro _ _ ⟨⟩
    obtain ⟨E, hE, hx⟩ := raises_shown he.closed hF hx
    exact ⟨E, hE, he.shown E hE, hx⟩
  | jumped j _ =>
    intro ⟨hj, _⟩
    cases j with
    | brk => exact absurd hj Bool.false_ne_true
    | cont => exact absurd hj Bool.false_ne_true
    | ret v => exact .inr (.inr ⟨ofBool hj, fun _ _ h => nomatch h⟩)
  | ended why s =>
    cases why with
    | panic => exact fun _ => .inr (.inr ⟨⟨_, rfl⟩, fun _ _ h => nomatch h⟩)
    | raisedAfterResume => exact fun _ => .inr (.inl ⟨s, rfl⟩)
  | performed op => exact fun ⟨⟨_, _, hop, _⟩, _⟩ => (performs_none he.closed hop).elim
  | outOfFuel => exact fun _ => .inl rfl
  | stuck => exact fun h => h.elim

end Stilt.Programs
