/-!
# The names in a row, and rows that meet

An element of a row is written as a word: `io` and `async` are labels, an uppercase name is an
effect, and any other lowercase name is a row variable. So a variable may not be called `io`,
and `panic` and `alloc`, which are inferred and never written, name nothing in a row
(effects.effect-names). With this check each element has one reading at most (`one_reading`);
without it `fn f<io>() / io` has two.

Where the types of branches or elements meet, their rows are joined, and a row holds one
`raise` label. `meet` reads the expressions in order, as a checker does, and the error is at the
first that brings a second error type (effects.rows-that-meet). `meet_error` says that this
expression is there exactly when two of them raise different types, and that the ones before it
agree.
-/

namespace Stilt.Names.RowNames

/-- What an element of a row can be read as. -/
inductive Reading where
  | label (name : String)
  | «variable» (name : String)
  | effect (name : String)
  deriving DecidableEq, Repr

/-- The labels that a row may hold as a word. -/
def labels : List String := ["io", "async"]

/-- The effects that are inferred and never written (facts.implicit-effects). -/
def implicit : List String := ["panic", "alloc"]

/-- Every reading of a word in a row, where `vars` are the row variables in scope and `effects`
the effects. -/
def readings (vars effects : List String) (x : String) : List Reading :=
  (if x ∈ labels then [.label x] else []) ++ (if x ∈ vars then [.variable x] else []) ++
    if x ∈ effects then [.effect x] else []

/-- A function's row variables pass the check when none has a name of a label or of an implicit
effect: each such name is E0501 (effects.effect-names). `async` is a keyword, and no name. -/
def VarsOk (vars : List String) : Prop := ∀ v ∈ vars, v ∉ labels ∧ v ∉ implicit

/-- A row's word has one reading at most, so a reader knows what `io` is without looking at the
generics (effects.effect-names). An effect's name is uppercase, and no variable's or label's
is. -/
theorem one_reading {vars effects : List String} (ok : VarsOk vars)
    (upper : ∀ e ∈ effects, e ∉ vars ∧ e ∉ labels) (x : String) :
    (readings vars effects x).length ≤ 1 := by
  unfold readings
  by_cases hl : x ∈ labels
  · have hv : x ∉ vars := fun h => (ok x h).1 hl
    have he : x ∉ effects := fun h => (upper x h).2 hl
    simp [hl, hv, he]
  · by_cases hv : x ∈ vars
    · have he : x ∉ effects := fun h => (upper x h).1 hv
      simp [hl, hv, he]
    · by_cases he : x ∈ effects <;> simp [hl, hv, he]

/-- And `panic` and `alloc` have none, so writing one in a row is an error, never a variable
(effects.effect-names). -/
theorem implicit_unread {vars effects : List String} (ok : VarsOk vars)
    (upper : ∀ e ∈ effects, e ∉ implicit) {x : String} (hx : x ∈ implicit) :
    readings vars effects x = [] := by
  have hv : x ∉ vars := fun h => (ok x h).2 hx
  have he : x ∉ effects := fun h => upper x h hx
  have hl : x ∉ labels := by
    simp only [implicit, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  simp [readings, hl, hv, he]

/-- With a variable named `io`, the row `/ io` has two readings. -/
example : readings ["io"] [] "io" = [.label "io", .variable "io"] ∧
    readings ["panic"] [] "panic" = [.variable "panic"] := by decide

/-! ## Rows that meet -/

variable {E : Type} [DecidableEq E]

/-- Joins what each expression raises, in order: the type that they raise together, or the
expression, by its place, that brings a second one. `none` is an expression that raises
nothing. -/
def meet (sofar : Option E) (place : Nat) : List (Option E) → Except Nat (Option E)
  | [] => .ok sofar
  | none :: es => meet sofar (place + 1) es
  | some e :: es => match sofar with
    | none => meet (some e) (place + 1) es
    | some f => if e = f then meet sofar (place + 1) es else .error place

/-- When the rows meet, their one error type is the type of each expression that raises, and
some expression raises it (effects.rows-that-meet). -/
theorem meet_ok {sofar : Option E} {place : Nat} {es : List (Option E)} {r : Option E}
    (h : meet sofar place es = .ok r) :
    (∀ e, some e ∈ es ∨ sofar = some e → r = some e) ∧
      ∀ e, r = some e → some e ∈ es ∨ sofar = some e := by
  induction es generalizing sofar place with
  | nil =>
      simp only [meet, Except.ok.injEq] at h
      subst h
      simp
  | cons x es ih =>
      cases x with
      | none => simpa using ih h
      | some e =>
          cases sofar with
          | none =>
              have := ih (sofar := some e) h
              simp only [List.mem_cons, Option.some.injEq, reduceCtorEq, or_false] at this ⊢
              exact ⟨fun f hf => this.1 f (by rcases hf with rfl | hf <;> simp_all),
                fun f hf => (this.2 f hf).elim .inr fun h => .inl h.symm⟩
          | some f =>
              simp only [meet] at h
              split at h
              · next he =>
                  subst he
                  have := ih h
                  simp only [List.mem_cons, Option.some.injEq] at this ⊢
                  exact ⟨fun g hg => this.1 g (by rcases hg with (rfl | hg) | hg <;> simp_all),
                    fun g hg => (this.2 g hg).elim (fun h => .inl (.inr h)) .inr⟩
              · cases h

/-- When they don't, the error is at the first expression whose error type isn't the one before
it: every expression before it that raises agrees, and it differs (effects.rows-that-meet).

Missing from effects.rows-that-meet: which of E0311 and E0503 the error is, by whether the
expression is a closure literal, and the raise in the closure that E0503 is at. -/
theorem meet_error {sofar : Option E} {place n : Nat} {es : List (Option E)}
    (h : meet sofar place es = .error n) :
    ∃ before e f after, es = before ++ some e :: after ∧ n = place + before.length ∧ e ≠ f ∧
      (some f ∈ before ∨ sofar = some f) ∧ ∀ g, some g ∈ before ∨ sofar = some g → g = f := by
  induction es generalizing sofar place with
  | nil => simp [meet] at h
  | cons x es ih =>
      cases x with
      | none =>
          obtain ⟨b, e, f, a, rfl, rfl, hne, hf, hall⟩ := ih h
          exact ⟨none :: b, e, f, a, rfl, by simp; omega, hne, by simpa using hf,
            by simpa using hall⟩
      | some e =>
          cases sofar with
          | none =>
              obtain ⟨b, e', f, a, rfl, rfl, hne, hf, hall⟩ := ih (sofar := some e) h
              refine ⟨some e :: b, e', f, a, rfl, by simp; omega, hne, ?_, ?_⟩
              · rcases hf with hf | hf
                · simp [hf]
                · simp only [Option.some.injEq] at hf; simp [hf]
              · intro g hg
                refine hall g ?_
                simp only [List.mem_cons, Option.some.injEq, reduceCtorEq, or_false] at hg
                rcases hg with rfl | hg
                · exact .inr rfl
                · exact .inl hg
          | some f =>
              simp only [meet] at h
              split at h
              · next he =>
                  subst he
                  obtain ⟨b, e', f, a, rfl, rfl, hne, hf, hall⟩ := ih h
                  refine ⟨some e :: b, e', f, a, rfl, by simp; omega, hne, ?_, ?_⟩
                  · rcases hf with hf | hf
                    · simp [hf]
                    · exact .inr hf
                  · intro g hg
                    refine hall g ?_
                    simp only [List.mem_cons, Option.some.injEq] at hg
                    rcases hg with (rfl | hg) | hg
                    · exact .inr rfl
                    · exact .inl hg
                    · exact .inr (by simp [hg])
              · next hne =>
                  simp only [Except.error.injEq] at h
                  exact ⟨[], e, f, es, rfl, by simp [h], hne, .inr rfl, by simp⟩

/-- So there is an error exactly when two expressions raise different types. -/
theorem meet_iff {es : List (Option E)} :
    (∃ r, meet none 0 es = .ok r) ↔ ∀ e f, some e ∈ es → some f ∈ es → e = f := by
  constructor
  · rintro ⟨r, h⟩ e f he hf
    have := (meet_ok h).1
    have a := this e (.inl he)
    rw [this f (.inl hf)] at a
    exact (Option.some.inj a).symm
  · intro h
    cases hm : meet none 0 es with
    | ok r => exact ⟨r, rfl⟩
    | error n =>
        obtain ⟨b, e, f, a, rfl, _, hne, hf, _⟩ := meet_error hm
        exact absurd (h e f (by simp) (by simpa using .inl (hf.resolve_right (by simp)))) hne

/-- `f` raises `A`, `g` nothing, `h` `B` and `k` `A`: the error is at `h`. -/
example : meet none 0 [some "A", none, some "B", some "A"] = .error 2 ∧
    meet none 0 [none, some "A", none, some "A"] = .ok (some "A") := ⟨rfl, rfl⟩

/-! ## One report for each variable -/

/-- The E0507 of a use: `vars` are the variables of the callee's signature, `passed v` the row
variables of the row that the use gives to `v`, and `unpaired` those of the caller that no
`catch` may surround. -/
def reports (vars : List String) (passed : String → List String) (unpaired : String → Bool) :
    List String := vars.filter fun v => (passed v).any unpaired

/-- A variable has one report exactly when its row holds an unpaired variable, however many it
holds, and what the use gives to another variable adds none and takes none away: a use that
gives `r` to two variables gets two, and mending one row leaves the other's
(effects.passing-reports).

Missing from effects.passing-reports: that a call that E0506 reports gets no E0507. -/
theorem reports_count {vars : List String} (distinct : vars.Nodup) {passed : String → List String}
    {unpaired : String → Bool} {v : String} (hv : v ∈ vars) :
    (reports vars passed unpaired).count v = if (passed v).any unpaired then 1 else 0 := by
  unfold reports
  split
  · next h =>
      rw [List.count_filter (p := fun v => (passed v).any unpaired) h, distinct.count,
        ite_eq_left hv]
  · next h =>
      refine List.count_eq_zero.mpr fun hm => h ?_
      exact (List.mem_filter.mp hm).2

/-- The paragraph's example: `r` passed to two variables gets two reports, and a row with two
unpaired variables gets one. -/
example : reports ["b", "t"] (fun _ => ["r"]) (· == "r") = ["b", "t"] ∧
    reports ["b", "t"] (fun v => if v = "b" then ["r", "s"] else []) (fun _ => true) = ["b"] := by
  decide

end Stilt.Names.RowNames
