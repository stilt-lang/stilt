import Stilt.Names.Tests

/-!
# What `stilt test` reports

`stilt test` gives a result for each test, each doc example and each property of the program's own
modules, by file and then in source order. `results_iff` proves that this fixes the whole report:
one list, and no other, has a result for each of them and nothing more, in that order. So two
implementations that find the same modules report the same, whatever the order in which they find
the modules and their parts.
-/

namespace Stilt.Names.Tests

/-- What has a result: a test by its name, and a doc line that begins with `ex:` or `prop:`. -/
inductive Kind where
  | test (name : String)
  | «example»
  | property
  deriving DecidableEq, Repr

/-- A test, a doc example or a property: where it is in its file, and how its run ends. A property
that has a counterexample ends as the case that fails does. -/
structure Item where
  place : Nat
  kind : Kind
  ends : End
  deriving DecidableEq, Repr

/-- A module: its file, whether it is one of the program's own, and what it tests, in the order in
which an implementation finds it. A module of the standard library, of a package or of a path
dependency isn't one of the program's own. -/
structure Module where
  path : String
  own : Bool
  items : List Item
  deriving DecidableEq, Repr

structure Program where
  modules : List Module
  errors : Bool
  deriving DecidableEq, Repr

/-- What the command does: it reports the program's errors and runs nothing, a fatal end stops it,
or it has a result for each item, known by its file and its place in it. -/
inductive Answer where
  | errors
  | fatal
  | results (rs : List ((String × Nat) × Bool))
  deriving DecidableEq, Repr

/-- What a module tests, in source order. -/
def Module.run (m : Module) : List ((String × Nat) × End) :=
  (m.items.mergeSort fun i j => decide (i.place ≤ j.place)).map fun i => ((m.path, i.place), i.ends)

/-- What a program tests, in the order in which it runs. -/
def Program.items (p : Program) : List ((String × Nat) × End) :=
  ((p.modules.filter (·.own)).mergeSort fun a b => decide (a.path ≤ b.path)).flatMap Module.run

/-- `stilt test`. -/
def Program.test (p : Program) : Answer :=
  if p.errors then .errors else match report p.items with
    | none => .fatal
    | some rs => .results rs

/-- The order of results: by the paths of the files, then by the places in them. -/
def Before (x y : String × Nat) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

theorem Before.irrefl (x : String × Nat) : ¬Before x x := by
  rintro (h | ⟨_, h⟩)
  · exact String.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h

theorem Before.trans {x y z : String × Nat} : Before x y → Before y z → Before x z := by
  rintro (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
  · exact .inl (String.lt_trans h k)
  · exact .inl (k ▸ h)
  · exact .inl (h ▸ k)
  · exact .inr ⟨h.trans k, Nat.lt_trans h' k'⟩

/-- Two lists in one strict order with the same members are one list. -/
theorem ordered_unique {α : Type} {lt : α → α → Prop} (irrefl : ∀ x, ¬lt x x)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) : ∀ {a b : List α},
      a.Pairwise lt → b.Pairwise lt → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => nomatch (h y).2 List.mem_cons_self
  | x :: a, [], _, _, h => nomatch (h x).1 List.mem_cons_self
  | x :: a, y :: b, pa, pb, h => by
    obtain ⟨hx, ha⟩ := List.pairwise_cons.1 pa
    obtain ⟨hy, hb⟩ := List.pairwise_cons.1 pb
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).1 List.mem_cons_self) with e | m
      · exact e
      · rcases List.mem_cons.1 ((h y).2 List.mem_cons_self) with e | m'
        · exact e.symm
        · exact absurd (trans (hx y m') (hy x m)) (irrefl x)
    subst hxy
    congr 1
    refine ordered_unique irrefl trans ha hb fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with rfl | m
      · exact absurd (hx _ hz) (irrefl _)
      · exact m
    · rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with rfl | m
      · exact absurd (hy _ hz) (irrefl _)
      · exact m

theorem Module.run_mem {m : Module} {x : (String × Nat) × End} :
    x ∈ m.run ↔ ∃ i ∈ m.items, x = ((m.path, i.place), i.ends) := by
  simp only [Module.run, List.mem_map, List.mem_mergeSort]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

theorem Program.items_mem {p : Program} {x : (String × Nat) × End} : x ∈ p.items ↔
    ∃ m ∈ p.modules, m.own ∧ ∃ i ∈ m.items, x = ((m.path, i.place), i.ends) := by
  simp only [Program.items, List.mem_flatMap, List.mem_mergeSort, List.mem_filter, Module.run_mem,
    and_assoc]

/-- No two files have one path, and nothing in a file is at the place of another thing. -/
def Program.Apart (p : Program) : Prop :=
  (p.modules.map (·.path)).Nodup ∧ ∀ m ∈ p.modules, (m.items.map (·.place)).Nodup

/-- A sort by a key that no two members share is in the strict order of the key. -/
theorem sorted_strictly {α β : Type} {key : α → β} {le : β → β → Bool} {lt : β → β → Prop}
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (strict : ∀ x y, le x y = true → x ≠ y → lt x y) {l : List α} (h : (l.map key).Nodup) :
    (l.mergeSort fun x y => le (key x) (key y)).Pairwise fun x y => lt (key x) (key y) := by
  have hs := List.pairwise_mergeSort (le := fun x y => le (key x) (key y))
    (fun x y z => trans _ _ _) (fun x y => total _ _) l
  have hn : ((l.mergeSort fun x y => le (key x) (key y)).map key).Nodup :=
    ((List.mergeSort_perm l _).map key).nodup_iff.2 h
  exact (hs.and (List.pairwise_map.1 hn)).imp fun h => strict _ _ h.1 h.2

theorem Module.run_ordered {m : Module} (h : (m.items.map (·.place)).Nodup) :
    m.run.Pairwise fun x y => Before x.1 y.1 := by
  refine List.pairwise_map.2 ?_
  refine (sorted_strictly (key := Item.place) (le := fun a b => decide (a ≤ b)) (lt := (· < ·))
    (fun x y => by simpa using Nat.le_total x y) (fun x y z => by simpa using Nat.le_trans)
    (fun x y h hne => Nat.lt_of_le_of_ne (by simpa using h) hne) h).imp ?_
  exact fun h => .inr ⟨rfl, h⟩

theorem Program.items_ordered {p : Program} (h : p.Apart) :
    p.items.Pairwise fun x y => Before x.1 y.1 := by
  refine List.pairwise_flatMap.2 ⟨fun m hm => ?_, ?_⟩
  · exact Module.run_ordered (h.2 m (List.mem_filter.1 (List.mem_mergeSort.1 hm)).1)
  · have hown : ((p.modules.filter (·.own)).map (·.path)).Nodup :=
      h.1.sublist (List.filter_sublist.map _)
    refine (sorted_strictly (key := Module.path) (le := fun a b => decide (a ≤ b)) (lt := (· < ·))
      (fun x y => by simpa using String.le_total x y) (fun x y z => by simpa using String.le_trans)
      (fun x y h hne => ?_) hown).imp ?_
    · have : x ≤ y := by simpa using h
      exact Classical.byContradiction fun hn => hne (String.le_antisymm this hn)
    · intro a b hab x hx y hy
      obtain ⟨i, _, rfl⟩ := Module.run_mem.1 hx
      obtain ⟨j, _, rfl⟩ := Module.run_mem.1 hy
      exact .inl hab

/-- **What `stilt test` reports** (program.running-tests, program.test-order): the results are the
one list that has a result for each test, doc example and property of the program's own modules and
for nothing else, in the order of the files' paths and then of the places in each file. There are
results exactly when the program has no error and nothing ends the run. A property has its result
among those of the tests and examples of its file, at its own line (tests.property-results).

Missing from program.running-tests: what the tests print, and that a cached result is the one that
a run would give.

Missing from tests.property-results: the phase that checks a property, and cached results. -/
theorem results_iff {p : Program} (h : p.Apart) {rs : List ((String × Nat) × Bool)} :
    p.test = .results rs ↔ p.errors = false ∧
      (∀ m ∈ p.modules, m.own → ∀ i ∈ m.items, i.ends ≠ .fatal) ∧
      rs.Pairwise (fun x y => Before x.1 y.1) ∧
      ∀ x, x ∈ rs ↔ ∃ m ∈ p.modules, m.own ∧
        ∃ i ∈ m.items, x = ((m.path, i.place), decide (i.ends = .finished)) := by
  have fatal : (∀ m ∈ p.modules, m.own → ∀ i ∈ m.items, i.ends ≠ .fatal) ↔
      ∀ t ∈ p.items, t.2 ≠ .fatal := by
    simp only [Program.items_mem]
    constructor
    · rintro h _ ⟨m, hm, ho, i, hi, rfl⟩
      exact h m hm ho i hi
    · exact fun h m hm ho i hi => h _ ⟨m, hm, ho, i, hi, rfl⟩
  have known : (∀ t ∈ p.items, t.2 ≠ .fatal) → ∃ rs, report p.items = some rs ∧
      rs.Pairwise (fun x y => Before x.1 y.1) ∧ ∀ x, x ∈ rs ↔ ∃ m ∈ p.modules, m.own ∧
        ∃ i ∈ m.items, x = ((m.path, i.place), decide (i.ends = .finished)) := by
    intro hf
    refine ⟨_, report_all hf, List.pairwise_map.2 (Program.items_ordered h), fun x => ?_⟩
    simp only [List.mem_map, Program.items_mem]
    constructor
    · rintro ⟨_, ⟨m, hm, ho, i, hi, rfl⟩, rfl⟩
      exact ⟨m, hm, ho, i, hi, rfl⟩
    · rintro ⟨m, hm, ho, i, hi, rfl⟩
      exact ⟨_, ⟨m, hm, ho, i, hi, rfl⟩, rfl⟩
  rw [fatal]
  unfold Program.test
  cases p.errors with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_and]
    constructor
    · intro hr
      have hf : ∀ t ∈ p.items, t.2 ≠ .fatal := by
        rintro ⟨x, e⟩ ht rfl
        rw [report_fatal ht] at hr
        cases hr
      obtain ⟨rs', h1, h2, h3⟩ := known hf
      rw [h1] at hr
      cases hr
      exact ⟨hf, h2, h3⟩
    · rintro ⟨hf, h2, h3⟩
      obtain ⟨rs', h1, h2', h3'⟩ := known hf
      rw [h1]
      exact congrArg _ (ordered_unique (lt := fun x y => Before x.1 y.1)
        (fun x => Before.irrefl x.1) Before.trans h2' h2 fun x => (h3' x).trans (h3 x).symm)

/-- `src/b.lt` is found first and reports last, the property between the test above it and the
example below it, and the package's test isn't run. -/
example : (Program.mk [⟨"src/b.lt", true, [⟨0, .test "last", .finished⟩]⟩,
      ⟨"deps/json/src/json.lt", false, [⟨0, .test "theirs", .panicked⟩]⟩,
      ⟨"src/a.lt", true, [⟨50, .example, .raised⟩, ⟨0, .test "first", .finished⟩,
        ⟨30, .property, .finished⟩]⟩] false).test =
    .results [(("src/a.lt", 0), true), (("src/a.lt", 30), true), (("src/a.lt", 50), false),
      (("src/b.lt", 0), true)] := by
  refine (results_iff (by simp [Program.Apart])).2 ?_
  refine ⟨rfl, by simp, ?_, fun x => ?_⟩
  · simp only [List.pairwise_cons, Before]
    decide
  · simp [or_assoc, or_comm, or_left_comm]

/-- A program with errors reports them, and none of its tests. -/
example (ms : List Module) : (Program.mk ms true).test = .errors := rfl

end Stilt.Names.Tests
