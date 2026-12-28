import Stilt.Names.Sorted

/-!
# Running tests

`stilt test` runs the tests of each file in source order, and the files in the order of
their paths (program.test-order). A test that raises, panics or calls `exit` fails, and the
others still run, but a stack overflow or running out of memory ends every test
(program.test-results). A test here is what its body ends with: what it prints, and how
tests that share the world could change one another, are outside the model.
-/

namespace Stilt.Names.Tests

/-- How a test's body ends (program.test-results). -/
inductive End where
  | finished | raised | panicked | exited
  /-- A stack overflow, or running out of memory. -/
  | fatal
  deriving DecidableEq, Repr

/-- A file: its path and its tests, in source order. -/
structure File where
  path : String
  tests : List (String × End)
  deriving DecidableEq, Repr

/-- The tests of a program, in the order in which they run (program.test-order).
`Stilt.Programs.Results` has the doc examples and the properties with them. -/
def order (files : List File) : List (String × End) :=
  (files.mergeSort fun a b => decide (a.path ≤ b.path)).flatMap (·.tests)

/-- What `stilt test` reports: what each test is known by and whether it passed, or nothing when
one ended them all, with status 134 (program.test-results). -/
def report {α : Type} : List (α × End) → Option (List (α × Bool))
  | [] => some []
  | (_, .fatal) :: _ => none
  | (x, e) :: rest => (report rest).map ((x, e = .finished) :: ·)

/-- The report doesn't depend on the order in which the files were found. -/
theorem order_files {a b : List File} (h : (a.map (·.path)).Nodup) (hp : a.Perm b) :
    order a = order b := by
  have := sort_order (key := File.path) (le := fun x y => decide (x ≤ y))
    (fun x y => by simpa using String.le_total x y)
    (fun x y z => by simpa using String.le_trans)
    (fun x y h h' => String.le_antisymm (by simpa using h) (by simpa using h')) h hp
  simp [order, this]

/-- A failed test stops no other: without a fatal end, every test has its result, which its
own body alone decides (program.test-results). That the others still run is how `report` is
defined: what is proved is that no result depends on another test's.

Missing from program.test-results: the message of a fatal end. -/
theorem report_all {α : Type} {ts : List (α × End)} (h : ∀ t ∈ ts, t.2 ≠ .fatal) :
    report ts = some (ts.map fun t => (t.1, decide (t.2 = .finished))) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨x, e⟩ := t
      have he : e ≠ .fatal := h (x, e) (by simp)
      have := ih fun t ht => h t (by simp [ht])
      cases e <;> first | exact absurd rfl he | simp [report, this]

/-- A fatal end leaves no result, not even those of the tests before it
(program.test-results). -/
theorem report_fatal {α : Type} {ts : List (α × End)} {x : α} (h : (x, .fatal) ∈ ts) :
    report ts = none := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
      obtain ⟨y, e⟩ := t
      rcases List.mem_cons.mp h with h' | h'
      · cases h'; rfl
      · cases e <;> simp [report, ih h']

/-- `b.lt` was found first, and runs last. The test that panics fails alone. -/
example : report (order [⟨"src/b.lt", [("third", .finished)]⟩,
    ⟨"src/a.lt", [("first", .panicked), ("second", .finished)]⟩]) =
      some [("first", false), ("second", true), ("third", true)] := by
  have : order [⟨"src/b.lt", [("third", .finished)]⟩,
      ⟨"src/a.lt", [("first", .panicked), ("second", .finished)]⟩] =
      order [⟨"src/a.lt", [("first", .panicked), ("second", .finished)]⟩,
        ⟨"src/b.lt", [("third", .finished)]⟩] :=
    order_files (by decide) (List.Perm.swap _ _ _)
  rw [this, order, List.mergeSort_of_pairwise (by
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      false_implies, implies_true, List.Pairwise.nil, and_true]
    decide)]
  rfl

end Stilt.Names.Tests
