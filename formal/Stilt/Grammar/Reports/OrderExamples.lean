import Stilt.Grammar.Reports.Order

/-!
# The order of diagnostics, on programs

The programs of the implementations' tests of the order (errors.order), each with an unknown name in
each declaration, and the order in which these are listed.
-/

namespace Stilt.Grammar.Reports

open Stilt.Lexical Stilt.Recovery

/-- How many characters come before the first place where a text holds another. -/
def placeIn (w : Text) : Text → Nat
  | [] => 0
  | c :: cs => if w.isPrefixOf (c :: cs) then 0 else placeIn w cs + 1

/-- The places of the unknown names of a program's files. -/
def placesOf (fs : Files) (names : List Text) : List (Text × Observed) :=
  names.filterMap fun w => (fs.find? fun f => placeIn w f.2 < f.2.length).map fun f =>
    (w, ⟨⟨f.1, placeIn w f.2⟩, 211⟩)

/-- The unknown names of a program's files, in the order in which they are listed. -/
def listedNames (fs : Files) (names : List Text) : List Text :=
  let found := placesOf fs names
  (listing [] (declared fs (found.map (·.2)))).filterMap fun o =>
    (found.find? (·.2 = o)).map (·.1)

/-- `visit` by recursion on its fuel alone, which the kernel computes. -/
def visitAll (names : Nat → List Nat) : (fuel : Nat) → List Nat → Visit → Visit
  | 0, _, s => s
  | f + 1, is, s => is.foldl (init := s) fun s i =>
      if i ∈ s.met then s
      else
        let r := visitAll names f (names i) { s with met := i :: s.met }
        { r with listed := r.listed ++ [i] }

theorem visitAll_eq {names : Nat → List Nat} (f : Nat) : ∀ (is : List Nat) (s : Visit),
    visit names f is s = visitAll names f is s := by
  induction f with
  | zero => intro is s; cases is <;> simp [visit, visitAll]
  | succ f ih =>
    intro is
    induction is with
    | nil => intro s; simp [visit, visitAll]
    | cons i is ihs =>
      intro s
      rw [visit]
      simp only [visitAll, List.foldl_cons]
      split
      · rw [ihs]; rfl
      · rw [ihs, ih]; rfl

/-- What the kernel computes of the order of names that are given in the order of their places, and
so need no sorting. -/
theorem listedNames_eq {fs : Files} {names : List Text}
    (h : ((placesOf fs names).map (·.2)).Pairwise (Observed.le · ·)) :
    listedNames fs names
      = let found := placesOf fs names
        let ds := declarations fs (found.map (·.2))
        ((visitAll (namesOf ds) ds.length (List.range ds.length) {}).listed.flatMap
          (foundAt ds)).filterMap fun o => (found.find? (·.2 = o)).map (·.1) := by
  simp only [listedNames, listing, declared, causesFirst, visits, visitAll_eq, List.mergeSort_nil,
    List.nil_append, List.mergeSort_of_pairwise h]

/-- A declaration comes before the code of another file that names it. -/
theorem order_files :
    listedNames [([1], text% "use numbers\n\ntest \"doubles\" { assert numbers.double(2) == no_a }\n
test \"alone\" { assert no_b }\n"), ([2], text% "pub fn double(n: i64) -> i64 { n * no_c }\n")]
      [text% "no_a", text% "no_b", text% "no_c"] = [text% "no_c", text% "no_a", text% "no_b"] :=
  (listedNames_eq (by decide +kernel)).trans (by decide +kernel)

/-- A chain of uses is listed from its end. -/
theorem order_chain :
    listedNames [([1], text% "test \"first\" { assert first(1) == no_a }
fn first(n: i64) -> i64 { second(n) + no_b }\nfn second(n: i64) -> i64 { n + no_c }\n")]
      [text% "no_a", text% "no_b", text% "no_c"] = [text% "no_c", text% "no_b", text% "no_a"] :=
  (listedNames_eq (by decide +kernel)).trans (by decide +kernel)

/-- Of the declarations of a cycle, the first comes last. -/
theorem order_cycle :
    listedNames [([1], text% "fn even(n: i64) -> bool { odd(n - no_a) }
fn odd(n: i64) -> bool { even(n - no_b) }\nfn alone() -> i64 { no_c }\n")]
      [text% "no_a", text% "no_b", text% "no_c"] = [text% "no_b", text% "no_a", text% "no_c"] :=
  (listedNames_eq (by decide +kernel)).trans (by decide +kernel)

/-- A member is a declaration, and its doc comments are apart. -/
theorem order_members :
    listedNames [([1], text% "type Box = { n: i64 }\n\nimpl Box {
  fn twice(self) -> i64 { self.once() + no_a }\n\n  /// ex: Box { n: 1 }.twice() == no_b
  fn once(self) -> i64 { self.n + no_c }\n}\n")]
      [text% "no_a", text% "no_b", text% "no_c"] = [text% "no_c", text% "no_a", text% "no_b"] :=
  (listedNames_eq (by decide +kernel)).trans (by decide +kernel)

end Stilt.Grammar.Reports
