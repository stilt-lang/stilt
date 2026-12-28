/-!
# What a conformance test expects

The decidable part of chapter 1: how a test's entries are matched with what an implementation
reports, which kind of test a file is, and what the header's keys make it expect.

- `passes_iff`: a test passes exactly when its entries are the diagnostics reported, each as many
  times, in any order (conformance.exact-matching).
- `kind_unique` and `no_kind_iff`: a test has one kind at most, and the ones without a kind are
  those that have a `PASS` or `FAIL` entry with an `ERROR` entry or a run key
  (conformance.kinds-of-test).
- `status_expected`: the status that a well-formed test expects (conformance.header-annotations,
  conformance.malformed-tests).
- `stdout_ends_in_newline`: no test can expect an output whose last line has no newline.
-/

namespace Stilt.Recovery.Suite

/-! ## Matching -/

/-- What conformance reads of a diagnostic: its code, its file and its line
(conformance.diagnostic-text). -/
structure Report where
  code : String
  file : String
  line : Nat
  deriving DecidableEq

/-- The entries that no report meets, and the reports that no entry expects: each entry takes one
report. -/
def unmatched : List Report → List Report → List Report × List Report
  | [], rs => ([], rs)
  | e :: es, rs =>
    if e ∈ rs then unmatched es (rs.erase e)
    else ((e :: (unmatched es rs).1), (unmatched es rs).2)

/-- A test's entries match the reports. -/
def passes (es rs : List Report) : Bool := unmatched es rs == ([], [])

/-- **Exact matching** (conformance.exact-matching): the entries are the reports, in any order,
each as many times. -/
theorem passes_iff : ∀ {es rs : List Report}, passes es rs = true ↔ es.Perm rs
  | [], rs => by
    simp only [passes, unmatched, beq_iff_eq, Prod.mk.injEq, true_and]
    exact ⟨fun h => h ▸ .refl _, fun h => List.nil_perm.1 h⟩
  | e :: es, rs => by
    have ih := passes_iff (es := es) (rs := rs.erase e)
    simp only [passes, unmatched, beq_iff_eq] at ih ⊢
    by_cases h : e ∈ rs
    · rw [ite_eq_left h, ih]
      exact ⟨fun hp => (hp.cons e).trans (List.perm_cons_erase h).symm,
        fun hp => (List.perm_cons e).1 (hp.trans (List.perm_cons_erase h))⟩
    · rw [ite_eq_right h]
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_iff]
      exact fun hp => h (hp.subset List.mem_cons_self)

/-- Two identical diagnostics on one line need two entries. -/
example : let d : Report := ⟨"E0211", "main.lt", 3⟩
    passes [d] [d, d] = false ∧ passes [d, d] [d, d] = true ∧ passes [d, d] [d] = false := by
  decide

/-- The verdict doesn't depend on the order of either list, so a test says nothing of the order of
diagnostics. -/
theorem passes_perm {es es' rs rs' : List Report} (he : es.Perm es') (hr : rs.Perm rs') :
    passes es rs = passes es' rs' := by
  rw [Bool.eq_iff_iff, passes_iff, passes_iff]
  exact ⟨fun h => (he.symm.trans h).trans hr, fun h => (he.trans h).trans hr.symm⟩

/-! ## Kinds of test -/

/-- The run keys of a header, with their values. -/
structure Header where
  args : Option (List String) := none
  stdin : Option (List UInt8) := none
  runOutput : Option (List Char) := none
  stdout : Option (List (List Char)) := none
  stderr : Option (List (List Char)) := none
  exit : Option Nat := none
  panic : Option String := none
  panicAt : Option String := none

/-- A test: its header, and whether it has an `ERROR` entry and a `PASS` or `FAIL` entry. -/
structure Test where
  header : Header
  errors : Bool
  results : Bool

/-- It has a run key. -/
def Header.runs (h : Header) : Bool :=
  h.args.isSome || h.stdin.isSome || h.runOutput.isSome || h.stdout.isSome || h.stderr.isSome ||
    h.exit.isSome || h.panic.isSome || h.panicAt.isSome

inductive Kind where
  | check | testBlocks | run
  deriving DecidableEq

/-- **The kinds of test** (conformance.kinds-of-test), as the chapter states each. -/
def Is (t : Test) : Kind → Prop
  | .check => t.errors = true ∧ t.header.runs = false ∧ t.results = false
  | .testBlocks => t.results = true ∧ t.errors = false ∧ t.header.runs = false
  | .run => t.results = false ∧ (t.errors = true → t.header.runs = true)

/-- **A test has one kind at most.** -/
theorem kind_unique {t : Test} {k k' : Kind} (h : Is t k) (h' : Is t k') : k = k' := by
  cases k <;> cases k' <;> simp_all [Is]

/-- **The tests without a kind** are those whose `PASS` or `FAIL` entries stand with an `ERROR`
entry or with a run key, which the last rule of conformance.malformed-tests refuses. -/
theorem no_kind_iff {t : Test} :
    (∀ k, ¬Is t k) ↔ t.results = true ∧ (t.errors = true ∨ t.header.runs = true) := by
  constructor
  · intro h
    have h1 := h .check; have h2 := h .testBlocks; have h3 := h .run
    simp only [Is] at h1 h2 h3
    cases he : t.errors <;> cases hr : t.results <;> cases hk : t.header.runs <;> simp_all
  · rintro ⟨h1, h2⟩ k hk
    cases k <;> simp_all [Is]

/-! ## What a run test expects -/

/-- The status that a test expects: the header's, or its default
(conformance.header-annotations). -/
def Test.status (t : Test) : Nat :=
  t.header.exit.getD (if t.errors then 2 else if t.header.panic.isSome then 101 else 0)

/-- The rules of conformance.malformed-tests on the keys together.

Missing from conformance.malformed-tests: the rules on the text of annotations: unknown keys and
entries, keys given twice, malformed values and misplaced lines. -/
structure WellFormed (t : Test) : Prop where
  kind : ∃ k, Is t k
  oneOutput : t.header.runOutput.isSome = true → t.header.stdout.isSome = false
  exitOfErrors : t.errors = true → ∀ n, t.header.exit = some n → n = 2
  exitOfPanic : t.errors = false → t.header.panic.isSome = true → ∀ n, t.header.exit = some n →
    n = 101
  panicAt : t.header.panicAt.isSome = true → t.header.panic.isSome = true
  stderrOfStatus2 : t.header.stderr.isSome = true → t.status ≠ 2

/-- **The status that a well-formed test expects**: 2 for a program with errors, which `run` gives
however the program ends (conformance.run-statuses), 101 for a panic of a program without errors,
and the header's or 0 otherwise.

Missing from conformance.run-statuses: a program without `main`. -/
theorem status_expected {t : Test} (h : WellFormed t) :
    (t.errors = true → t.status = 2) ∧
      (t.errors = false → t.header.panic.isSome = true → t.status = 101) ∧
      (t.errors = false → t.header.panic = none → t.status = t.header.exit.getD 0) := by
  unfold Test.status
  refine ⟨fun he => ?_, fun he hp => ?_, fun he hp => ?_⟩
  · cases hx : t.header.exit with
    | none => simp [he]
    | some n => simp [h.exitOfErrors he n hx]
  · cases hx : t.header.exit with
    | none => simp [he, hp]
    | some n => simp [h.exitOfPanic he hp n hx]
  · simp [he, hp]

/-- A test of a program with errors never has a `stderr` block. -/
theorem no_stderr_with_errors {t : Test} (h : WellFormed t) (he : t.errors = true) :
    t.header.stderr = none := by
  cases hs : t.header.stderr with
  | none => rfl
  | some ls => exact absurd ((status_expected h).1 he) (h.stderrOfStatus2 (by rw [hs]; rfl))

/-- A block's text: each line, ended by a newline. -/
def joined (ls : List (List Char)) : List Char := ls.flatMap (· ++ ['\n'])

/-- The stdout that a run test expects (conformance.header-annotations,
conformance.kinds-of-test).

Missing from conformance.header-annotations: reading an annotation's line, and stdout with status
134, which isn't compared. -/
def Test.output (t : Test) : List Char :=
  match t.header.runOutput, t.header.stdout with
  | some s, _ => s ++ ['\n']
  | none, some ls => joined ls
  | none, none => []

theorem joined_ends : ∀ ls : List (List Char), joined ls = [] ∨ ∃ s, joined ls = s ++ ['\n']
  | [] => .inl rfl
  | l :: ls => by
    rcases joined_ends ls with h | ⟨s, h⟩
    · exact .inr ⟨l, by simp [joined, joined] at h ⊢; simp [h]⟩
    · exact .inr ⟨l ++ ['\n'] ++ s, by
        rw [show joined (l :: ls) = l ++ ['\n'] ++ joined ls from rfl, h]; simp⟩

/-- **No test can expect an output whose last line has no newline**: the stdout that a test
expects is empty or ends in one. So a program whose output is `x` alone, as that of
`io.write("x")`, passes no run test. -/
theorem stdout_ends_in_newline (t : Test) : t.output = [] ∨ ∃ s, t.output = s ++ ['\n'] := by
  unfold Test.output
  split
  · exact .inr ⟨_, rfl⟩
  · exact joined_ends _
  · exact .inl rfl

/-- A `stdout` block can state every other output. -/
theorem stdout_states : ∀ s : List Char, ∃ ls, joined ls = s ++ ['\n'] ∧ ∀ l ∈ ls, '\n' ∉ l
  | [] => ⟨[[]], rfl, by simp⟩
  | c :: s => by
    obtain ⟨ls, h, hl⟩ := stdout_states s
    by_cases hc : c = '\n'
    · subst hc
      exact ⟨[] :: ls, by rw [show joined ([] :: ls) = '\n' :: joined ls from rfl, h]; rfl,
        fun l hm => (List.mem_cons.1 hm).elim (fun h => h ▸ List.not_mem_nil) (hl l)⟩
    · cases ls with
      | nil => simp [joined] at h
      | cons l ls =>
        refine ⟨(c :: l) :: ls, by
          rw [show joined ((c :: l) :: ls) = c :: joined (l :: ls) from rfl, h]; rfl, fun k hk => ?_⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact fun hm => (List.mem_cons.1 hm).elim (fun h => hc h.symm) (hl l List.mem_cons_self)
        · exact hl k (List.mem_cons_of_mem _ hk)

/-! ## Tiers -/

inductive Tier where
  | core | advanced | «meta» | systems
  deriving DecidableEq

def Tier.rank : Tier → Nat
  | .core => 0 | .advanced => 1 | .«meta» => 2 | .systems => 3

/-- The suite of a tier (conformance.tiers): the tests of that tier and of those before it. A test
is given with the tier that its header names, if it names one.

Missing from conformance.tiers: the tier of a module and E0203. -/
def suiteOf {α : Type} (t : Tier) (tests : List (α × Option Tier)) : List (α × Option Tier) :=
  tests.filter fun x => (x.2.getD .core).rank ≤ t.rank

/-- **An implementation that passes the suite of a tier passes those of the tiers before it**, and
a test that names no tier is in every suite. -/
theorem suites_grow {α : Type} {t u : Tier} (h : t.rank ≤ u.rank) (tests : List (α × Option Tier))
    {x : α × Option Tier} : (x ∈ suiteOf t tests → x ∈ suiteOf u tests) ∧
      (x ∈ tests → x.2 = none → x ∈ suiteOf t tests) := by
  simp only [suiteOf, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Nat.le_trans h2 h⟩, fun h1 h2 => ⟨h1, by rw [h2]; exact Nat.zero_le _⟩⟩

/-! ## Examples -/

/-- A program with an error that is run and panics: `run` exits with status 2, and `exit: 101` is
malformed. -/
example : let t : Test := ⟨{ panic := some "check-error" }, true, false⟩
    Is t .run ∧ t.status = 2 ∧
      ¬WellFormed ⟨{ panic := some "check-error", exit := some 101 }, true, false⟩ :=
  ⟨⟨rfl, fun _ => rfl⟩, rfl, fun h => absurd (h.exitOfErrors rfl 101 rfl) (by decide)⟩

end Stilt.Recovery.Suite
