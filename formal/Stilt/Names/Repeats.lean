import Stilt.Names.Tests

/-!
# Names given twice, and limits as sets

A clause names each limit once, and a module each test once. A name given again is an error at
its later occurrence, which is otherwise ignored (program.header-limits,
program.test-declarations). This file proves that ignoring it is safe: what is left has the same
names, each once, in the order of their first occurrences (`kept_same`), and there is an error
exactly when a name repeats (`clean_iff`). So the report of `stilt test` tells every test of a
program from every other (`told_apart`).

A function type's limits are a set: two types are equal when they name the same limits in any
order, at every depth (declarations.function-type-limits). A compiler compares types by one
written form of each, and `norm_eq_iff` is that comparing the forms is comparing the sets.
-/

namespace Stilt.Names.Repeats

variable {α : Type} [DecidableEq α]

/-- The occurrences that are errors: each that has the name of an earlier one. `seen` is what
came before. -/
def again (seen : List α) : List α → List α
  | [] => []
  | x :: xs => if x ∈ seen then x :: again seen xs else again (x :: seen) xs

/-- What is left when they are ignored. -/
def kept (seen : List α) : List α → List α
  | [] => []
  | x :: xs => if x ∈ seen then kept seen xs else x :: kept (x :: seen) xs

theorem kept_mem {seen xs : List α} {x : α} : x ∈ kept seen xs ↔ x ∈ xs ∧ x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [kept]
  | cons y xs ih =>
      unfold kept
      split
      · next h =>
          rw [ih]
          constructor
          · rintro ⟨a, b⟩; exact ⟨.tail _ a, b⟩
          · rintro ⟨a, b⟩
            rcases List.mem_cons.mp a with rfl | a
            · exact absurd h b
            · exact ⟨a, b⟩
      · next h =>
          rw [List.mem_cons, ih, List.mem_cons, List.mem_cons, not_or]
          constructor
          · rintro (rfl | ⟨a, _, b⟩)
            · exact ⟨.inl rfl, h⟩
            · exact ⟨.inr a, b⟩
          · rintro ⟨a | a, b⟩
            · exact .inl a
            · by_cases e : x = y
              · exact .inl e
              · exact .inr ⟨a, e, b⟩

theorem kept_nodup {seen xs : List α} : (kept seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [kept]
  | cons y xs ih =>
      unfold kept
      split
      · exact ih
      · exact List.nodup_cons.mpr ⟨fun h => (kept_mem.mp h).2 (.head _), ih⟩

theorem kept_sublist {seen xs : List α} : (kept seen xs).Sublist xs := by
  induction xs generalizing seen with
  | nil => simp [kept]
  | cons y xs ih =>
      unfold kept
      split
      · exact ih.cons _
      · exact ih.cons_cons _

/-- Ignoring each later occurrence leaves the same names, each once and in order
(program.header-limits). -/
theorem kept_same (xs : List α) :
    (∀ x, x ∈ kept [] xs ↔ x ∈ xs) ∧ (kept [] xs).Nodup ∧ (kept [] xs).Sublist xs :=
  ⟨fun _ => by simp [kept_mem], kept_nodup, kept_sublist⟩

/-- Each occurrence is kept or is an error, never both and never neither. -/
theorem kept_or_again (seen xs : List α) :
    (kept seen xs).length + (again seen xs).length = xs.length := by
  induction xs generalizing seen with
  | nil => rfl
  | cons y xs ih =>
      unfold kept again
      split <;> simp only [List.length_cons]
      · rw [← ih seen]; omega
      · rw [← ih (y :: seen)]; omega

/-- There is no error exactly when no name repeats. -/
theorem clean_iff {seen xs : List α} (h : seen.Nodup) :
    again seen xs = [] ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [again]
  | cons y xs ih =>
      unfold again
      split
      · next hy => simp [hy]
      · next hy =>
          rw [ih (List.nodup_cons.mpr ⟨hy, h⟩)]
          simp only [List.nodup_cons, List.mem_cons, not_or]
          constructor
          · rintro ⟨a, b⟩
            refine ⟨⟨fun hx => (b y hx).1 rfl, a⟩, ?_⟩
            rintro x (rfl | hx)
            · exact hy
            · exact (b x hx).2
          · rintro ⟨⟨a, b⟩, c⟩
            exact ⟨b, fun x hx => ⟨fun e => a (e ▸ hx), c x (.inr hx)⟩⟩

/-! ## Reports made once -/

theorem kept_congr {s s' xs : List α} (h : ∀ x, x ∈ s ↔ x ∈ s') :
    kept s xs = kept s' xs := by
  induction xs generalizing s s' with
  | nil => rfl
  | cons y xs ih =>
      unfold kept
      by_cases hy : y ∈ s
      · rw [ite_eq_left hy, ite_eq_left ((h y).mp hy), ih h]
      · rw [ite_eq_right hy, ite_eq_right fun hs => hy ((h y).mpr hs)]
        congr 1
        exact ih fun x => by simp [h x]

theorem kept_append (seen as bs : List α) :
    kept seen (as ++ bs) = kept seen as ++ kept (as ++ seen) bs := by
  induction as generalizing seen with
  | nil => rfl
  | cons a as ih =>
      simp only [List.cons_append, kept]
      split
      · next h =>
          rw [ih, kept_congr (s := as ++ seen) (s' := a :: (as ++ seen))]
          intro x
          simp only [List.mem_append, List.mem_cons]
          constructor
          · exact .inr
          · rintro (rfl | h')
            · exact .inr h
            · exact h'
      · rw [ih, List.cons_append]
        congr 2
        apply kept_congr
        intro x
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)

/-- What a body lacks is reported once for each thing that it lacks, at the first use in source
order that needs it: a type and the trait that it doesn't implement
(traits.bound-reported-once), or a name that resolves to nothing (declarations.unknown-names).
`uses` is what each use of the body lacks, in order, and the uses after the first add no report.

Missing from traits.bound-reported-once: which traits a use needs. -/
theorem reported_once {uses : List α} {x : α} (hx : x ∈ uses) :
    ∃ before after, uses = before ++ x :: after ∧ x ∉ before ∧
      kept [] uses = kept [] before ++ x :: kept (x :: before) after ∧
      x ∉ kept [] before ∧ x ∉ kept (x :: before) after := by
  obtain ⟨before, after, rfl, h⟩ := List.eq_append_cons_of_mem hx
  refine ⟨before, after, rfl, h, ?_, fun hk => h (kept_mem.mp hk).1,
    fun hk => (kept_mem.mp hk).2 (.head _)⟩
  rw [kept_append, List.append_nil]
  simp only [kept, h, ite_false]

/-- `a[1.0]` and `a == b` on `a: Map<f64, str>`, then `a[2.0]`: two reports, for the first two
uses. -/
example : kept [] [("Hash", "f64"), ("Eq", "Map<f64, str>"), ("Hash", "f64")] =
    [("Hash", "f64"), ("Eq", "Map<f64, str>")] := by decide

/-! ## Tests -/

/-- A file's results, each under the file's path and the test's name, as `stilt test` writes
them. -/
def keys (files : List Tests.File) : List (String × String) :=
  files.flatMap fun f => f.tests.map fun t => (f.path, t.1)

/-- When no module names a test twice, no two tests of a program have one path and name, so
each result names its test (program.test-declarations).

Missing from program.test-declarations: the type and the effects of a test's body. -/
theorem told_apart {files : List Tests.File} (paths : (files.map (·.path)).Nodup)
    (own : ∀ f ∈ files, again [] (f.tests.map (·.1)) = []) : (keys files).Nodup := by
  unfold keys
  induction files with
  | nil => simp
  | cons f files ih =>
      simp only [List.map_cons, List.nodup_cons] at paths
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih paths.2 (fun g hg => own g (.tail _ hg)), ?_⟩
      · have := ((clean_iff .nil).mp (own f (.head _))).1
        exact List.pairwise_map.mpr ((List.pairwise_map.mp this).imp
          fun hab e => hab (Prod.mk.inj e).2)
      · intro a ha b hb e
        simp only [List.mem_map, List.mem_flatMap] at ha hb
        obtain ⟨t, _, rfl⟩ := ha
        obtain ⟨g, hg, u, _, rfl⟩ := hb
        exact paths.1 (List.mem_map.mpr ⟨g, hg, (Prod.mk.inj e).1.symm⟩)

/-- With one name twice in a file, two results have one name. -/
example :
    let f : Tests.File := ⟨"main.lt", [("a", .finished), ("a", .panicked)]⟩
    again [] (f.tests.map (·.1)) = ["a"] ∧ ¬(keys [f]).Nodup := by decide

/-! ## Limits -/

/-- The limits of a clause (declarations.limits, program.module-header). -/
inductive Limit where
  | panic | overflow | alloc | div | copy
  | fs | net | clock | env | console | rand | spawn | exec
  | locks | «unsafe»
  deriving DecidableEq, Repr

/-- Every limit, in one order. -/
def Limit.all : List Limit :=
  [.panic, .overflow, .alloc, .div, .copy, .fs, .net, .clock, .env, .console, .rand, .spawn,
    .exec, .locks, .«unsafe»]

theorem Limit.all_mem (l : Limit) : l ∈ Limit.all := by cases l <;> decide

/-- The facts of a body that go beyond a clause, each E0204 (facts.without). -/
def beyond (facts limits : List Limit) : List Limit := facts.filter (· ∈ limits)

/-- A clause with a limit named twice limits what it would with the limit named once, and so
does a clause with its limits in another order (program.header-limits, program.module-header,
declarations.limits).

Missing from program.header-limits: where the errors are.

Missing from program.module-header: the module's name, where the clause may stand, and E0204's
place.

Missing from declarations.limits: how the facts of a body are inferred, a clause on the line
after the signature, and an impl's function whose trait names no limit. -/
theorem beyond_same {a b : List Limit} (h : ∀ l, l ∈ a ↔ l ∈ b) (facts : List Limit) :
    beyond facts a = beyond facts b := by
  unfold beyond
  congr 1
  funext l
  simp [h l]

theorem beyond_kept (facts limits : List Limit) :
    beyond facts (kept [] limits) = beyond facts limits :=
  beyond_same (kept_same limits).1 facts

/-- Limits written in one order, each once. -/
def canon (ls : List Limit) : List Limit := Limit.all.filter (· ∈ ls)

theorem canon_mem {ls : List Limit} {l : Limit} : l ∈ canon ls ↔ l ∈ ls := by
  simp [canon, Limit.all_mem]

/-- Two lists of limits have one written form exactly when they name the same limits. -/
theorem canon_eq_iff {a b : List Limit} : canon a = canon b ↔ ∀ l, l ∈ a ↔ l ∈ b := by
  constructor
  · intro h l
    rw [← canon_mem, h, canon_mem]
  · intro h
    unfold canon
    congr 1
    funext l
    simp [h l]

/-- Types: a name, or a function's type with its parameter, its result and its limits. -/
inductive Ty where
  | base (n : String)
  | fn (arg res : Ty) (limits : List Limit)
  deriving DecidableEq, Repr

/-- Two types that are one: function types of equal parts, with the same limits in any order
(declarations.function-type-limits). -/
inductive Same : Ty → Ty → Prop
  | base (n) : Same (.base n) (.base n)
  | fn {a a' r r' l l'} : Same a a' → Same r r' → (∀ x, x ∈ l ↔ x ∈ l') →
      Same (.fn a r l) (.fn a' r' l')

/-- The one written form of a type. -/
def Ty.norm : Ty → Ty
  | .base n => .base n
  | .fn a r l => .fn a.norm r.norm (canon l)

/-- Comparing written forms is comparing types, so E0311 is given exactly where the limits
differ as sets, at any depth of a type (declarations.function-type-limits).

Missing from declarations.function-type-limits: E0202, how a type gets its limits by
unification, and a constructor named as a value. -/
theorem norm_eq_iff {t u : Ty} : t.norm = u.norm ↔ Same t u := by
  constructor
  · intro h
    induction t generalizing u with
    | base n =>
        cases u with
        | base m => simp only [Ty.norm, Ty.base.injEq] at h; exact h ▸ .base n
        | fn a r l => simp [Ty.norm] at h
    | fn a r l iha ihr =>
        cases u with
        | base m => simp [Ty.norm] at h
        | fn a' r' l' =>
            simp only [Ty.norm, Ty.fn.injEq] at h
            exact .fn (iha h.1) (ihr h.2.1) (canon_eq_iff.mp h.2.2)
  · intro h
    induction h with
    | base n => rfl
    | fn _ _ hl iha ihr => simp only [Ty.norm, iha, ihr, canon_eq_iff.mpr hl]

/-- The paragraph's examples: `fn() without {alloc, panic}` is `fn() without {panic, alloc}`,
and neither is `fn()` or `fn() without {alloc}`. Comparing the limits as they are written would
make the first two differ. -/
example :
    let f := Ty.fn (.base "()") (.base "()")
    (f [.alloc, .panic]).norm = (f [.panic, .alloc]).norm ∧
      (f [.alloc, .panic]).norm ≠ (f []).norm ∧
      (f [.alloc, .panic]).norm ≠ (f [.alloc]).norm ∧
      f [.alloc, .panic] ≠ f [.panic, .alloc] := by decide

/-- `without {alloc, panic, alloc}` has one error, at its third limit, and limits what
`without {alloc, panic}` does. -/
example : again [] [Limit.alloc, .panic, .alloc] = [.alloc] ∧
    kept [] [Limit.alloc, .panic, .alloc] = [.alloc, .panic] ∧
    beyond [.alloc, .div] [.alloc, .panic, .alloc] = [.alloc] := by decide

end Stilt.Names.Repeats
