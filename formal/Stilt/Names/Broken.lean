import Stilt.Names.Effects

/-!
# Running a program with errors

`run` runs a program that has errors: each body with one is replaced by a panic, raised
where the code is reached, and everything else runs (program.bodies-with-errors). This file
proves what that gives, on the language of `Stilt.Names.Effects`: the run does what the
program would do with its errors mended, up to the point where it reaches a body with an
error. So what it did is a start of what the mended program does (`broken_prefix`), and a
run that reaches no such body is the mended program's, whatever the bodies that it never
reached would have been (`unreached_same`).

Which bodies have an error, by an error in them or by meeting the error type, is outside the
model: `bad` is any set of functions.
-/

namespace Stilt.Names.Effects

/-- One run is a part of another: the same when it wasn't stopped, and otherwise it did the
first things that the other does. -/
def Out.Part (a b : Out) : Prop := (a.2 = false ∧ a = b) ∨ (a.2 = true ∧ a.1 <+: b.1)

theorem Out.Part.refl (a : Out) : a.Part a := by
  cases h : a.2 with
  | false => exact .inl ⟨h, rfl⟩
  | true => exact .inr ⟨h, List.prefix_refl _⟩

theorem Out.Part.then {a a' b b' : Out} (h : a.Part a') (h' : b.Part b') :
    (a.then b).Part (a'.then b') := by
  rcases h with ⟨ha, rfl⟩ | ⟨ha, hp⟩
  · have : ∀ c : Out, a.then c = (a.1 ++ c.1, c.2) := fun c => by simp [Out.then, ha]
    rw [this, this]
    rcases h' with ⟨hb, rfl⟩ | ⟨hb, hq⟩
    · exact .inl ⟨hb, rfl⟩
    · exact .inr ⟨hb, (List.prefix_append_right_inj _).mpr hq⟩
  · have : a.then b = a := by simp [Out.then, ha]
    rw [this]
    refine .inr ⟨ha, ?_⟩
    unfold Out.then
    split
    · exact hp
    · exact hp.trans (List.prefix_append _ _)

theorem broken_runs (P : Program) (bad : Nat → Bool) : ∀ n,
    (∀ v args, (call (guarded P bad) n v args).Part (call P n v args)) ∧
      ∀ trail held body,
        (calls (guarded P bad) n trail held body).Part (calls P n trail held body) := by
  have step : ∀ n, (∀ v args, (call (guarded P bad) n v args).Part (call P n v args)) →
      ∀ trail held body,
        (calls (guarded P bad) n trail held body).Part (calls P n trail held body) := by
    intro n hc trail held body
    induction body with
    | nil => rw [calls.eq_def, calls.eq_def]; exact .refl _
    | cons c body ih =>
        rw [calls.eq_def, calls.eq_def P]
        refine Out.Part.then ?_ ih
        cases c with
        | fn f args => exact hc _ _
        | held i args =>
            cases hv : held[i]? with
            | none => simp only [hv]; exact .refl _
            | some v => simp only [hv]; exact hc _ _
  intro n
  induction n with
  | zero =>
      have h : ∀ v args, (call (guarded P bad) 0 v args).Part (call P 0 v args) :=
        fun v args => by rw [call.eq_def, call.eq_def]; exact .refl _
      exact ⟨h, step 0 h⟩
  | succ n ih =>
      have h : ∀ v args, (call (guarded P bad) (n + 1) v args).Part (call P (n + 1) v args) := by
        rintro ⟨f, trail, captured⟩ args
        rw [call.eq_def, call.eq_def P]
        cases hb : bad f with
        | true =>
            simp only [guarded, hb, ite_true]
            exact .inr ⟨rfl, List.nil_prefix⟩
        | false =>
            have : guarded P bad f = P f := by simp [guarded, hb]
            simp only [this]
            cases P f with
            | native does => exact .refl _
            | code p body => cases body with
              | none => exact .refl _
              | some body => exact ih.2 _ _ _
      exact ⟨h, step _ h⟩

/-- A program with errors does the first things that it would do with its errors mended:
nothing that it prints depends on how they are (program.bodies-with-errors).

Missing from program.bodies-with-errors: constants, which panic when they are read, methods,
and which bodies have an error. -/
theorem broken_prefix (P : Program) (bad : Nat → Bool) (n start : Nat) :
    (runFrom (guarded P bad) n start).1 <+: (runFrom P n start).1 := by
  unfold runFrom
  rcases (broken_runs P bad n).1 (.mk start [] []) [] with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]; exact List.prefix_refl _
  · exact h

/-- A run that no error stops is the run of the mended program (program.bodies-with-errors,
"everything else runs"). -/
theorem unreached_same {P : Program} {bad : Nat → Bool} {n start : Nat}
    (h : (runFrom (guarded P bad) n start).2 = false) :
    runFrom (guarded P bad) n start = runFrom P n start := by
  rcases (broken_runs P bad n).1 (.mk start [] []) [] with ⟨_, h'⟩ | ⟨h', _⟩
  · exact h'
  · exact absurd h (by rw [show (runFrom (guarded P bad) n start).2 = true from h']; simp)

/-- A `main` with an error panics as soon as the program starts
(program.bodies-with-errors). -/
example (P : Program) : runFrom (guarded P (· == 0)) 5 0 = ([], true) := by
  rw [runFrom, call.eq_def]; simp [guarded]

end Stilt.Names.Effects
