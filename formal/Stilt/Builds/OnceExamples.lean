import Stilt.Builds.OncePrograms

/-!
# One test for a loop: what it needs

A loop that the pass accepts, and for each condition of `Once` a program that breaks it and shows
something else once its tests are left out.
-/

namespace Stilt

namespace Builds

namespace OnceExamples

/-- `a + b`, wrapping. -/
def add : Prim where
  eval ns := .ok (ns.getD 0 0 + ns.getD 1 0)
  total := true
  sound _ _ := ⟨_, rfl⟩

/-- `a < b`. -/
def less : Prim where
  eval ns := .ok (if ns.getD 0 0 < ns.getD 1 0 then 1 else 0)
  total := true
  sound _ _ := ⟨_, rfl⟩

/-- Runs `c` with `i` from 0 to `n`. -/
def count (i t : Var) (n : Int64) (c : Code) : Code :=
  .stmt (.set i (.num 0)) ;;
  .block 0 (.loop (
    .stmt (.prim t less [.var i, .num n] .proved) ;;
    .ite (.var t) .skip (.br 0) ;;
    c ;;
    .stmt (.prim i add [.var i, .num 1] .proved)))

/-- `x = [0, 0]`. -/
def pair (x : Var) : Code :=
  .stmt (.new x) ;; .stmt (.push x [] (.num 0) .proved 0) ;; .stmt (.push x [] (.num 0) .proved 0)

/-- `x[i] = i`, leaving out `skip` tests. -/
def fill (x i : Var) (skip : Nat) : Code := .stmt (.store x [.var i] (.copy i) (.checked 1) skip)

/-- Prints `x[path]`. -/
def show' (x : Var) (path : List Atom) : Code :=
  .stmt (.read 9 x path (.checked 2)) ;; .stmt (.print (.var 9))

/-- What code shows over the heap, and how it ends. -/
def shown (c : Code) : End × List Int64 :=
  let o := Counted.machine.run [] 5 c (.start [])
  (o.how, o.state.world.out)

/-! ## A loop that the pass accepts

`ys = xs`, then `ys[i] = i` for each `i`: the first write would copy the list that `xs` holds too,
and the next would only test. -/

/-- The loop, with `before` ahead of it. -/
def copied (before : Code → Code) (skip : Nat) : Code :=
  pair 2 ;; .stmt (.set 3 (.copy 2)) ;; before (count 0 1 2 (fill 3 0 skip)) ;;
    show' 2 [.num 1] ;; show' 3 [.num 1]

/-- The test of `x[path]`, then the rest. -/
def testFirst (x : Var) (path : List Atom) (c : Code) : Code := .stmt (.unique x path) ;; c

theorem copied_once : Once [] (fun _ => []) (copied id 0) (copied (testFirst 3 []) 1) [] := by
  have hpair : Once [] (fun _ => []) (pair 2) (pair 2) [⟨.list, 2, []⟩] :=
    .weaken (F' := []) (G' := [⟨.sole, 2, []⟩]) (by simp) (by simp [Implied])
      (.seq (F' := []) (.stmt rfl rfl (by simp))
        (.seq (F' := []) (.stmt rfl rfl (by simp)) (.stmt rfl rfl (by decide))))
  have hloop : Once [⟨.sole, 3, []⟩] (fun _ => []) (count 0 1 2 (fill 3 0 0))
      (count 0 1 2 (fill 3 0 1)) [] :=
    .seq (F' := [⟨.sole, 3, []⟩]) (.stmt rfl rfl (by decide)) (.block (.loop
      (.seq (F' := [⟨.sole, 3, []⟩]) (.stmt rfl rfl (by decide))
        (.seq (F' := [⟨.sole, 3, []⟩]) (.ite .skip (.br (by simp)))
          (.seq (F' := [⟨.sole, 3, []⟩]) (.stmt rfl (by decide) (by decide))
            (.stmt rfl rfl (by decide)))))))
  have hshow : ∀ x p, Once [] (fun _ => []) (show' x p) (show' x p) [] := fun x p =>
    .refl ⟨rfl, rfl⟩
  exact .seq hpair (.seq (F' := [⟨.list, 3, []⟩]) (.stmt rfl rfl (by decide))
    (.seq (.test (F' := [⟨.sole, 3, []⟩]) (by simp) (by decide) hloop)
      (.seq (hshow 2 _) (hshow 3 _))))

example : shown (copied id 0) = (.next, [0, 1]) := by decide
example : shown (copied (testFirst 3 []) 1) = (.next, [0, 1]) := by decide

/-! ## What each condition is for -/

/-- No test before the loop: the writes show through `xs`. -/
example : shown (copied id 1) = (.next, [1, 1]) := by decide

/-- A loop that shares the list again in each turn, as a closure that captures it does: the test
before it finds the list held alone, and each turn's write shows through the copy. -/
def sharedInside (skip : Nat) : Code :=
  pair 2 ;; testFirst 2 [] (count 0 1 2 (
    .stmt (.set 3 (.copy 2)) ;; fill 2 0 skip ;; show' 3 [.var 0]))

example : shown (sharedInside 0) = (.next, [0, 0]) := by decide
example : shown (sharedInside 1) = (.next, [0, 1]) := by decide

/-- A list of two rows, which are one list. -/
def grid : Code :=
  pair 2 ;; .stmt (.new 4) ;; .stmt (.push 4 [] (.copy 2) .proved 0) ;;
    .stmt (.push 4 [] (.copy 2) .proved 0)

/-- `grid[0][i] = i` for each `i`, which leaves out `skip` tests. -/
def rows (path : List Atom) (skip : Nat) : Code :=
  grid ;; testFirst 4 path (count 0 1 2 (
    .stmt (.store 4 [.num 0, .var 0] (.copy 0) (.checked 1) skip))) ;;
    show' 4 [.num 0, .num 1] ;; show' 4 [.num 1, .num 1]

/-- The test of the outer list says nothing of its rows, so it stands for the outer test alone;
the test of `grid[0]` stands for both. -/
example : shown (rows [] 0) = (.next, [1, 0]) := by decide
example : shown (rows [] 1) = (.next, [1, 0]) := by decide
example : shown (rows [] 2) = (.next, [1, 1]) := by decide
example : shown (rows [.num 0] 2) = (.next, [1, 0]) := by decide

/-- An index of the place that changes after its test: another row is written. -/
def moved (skip : Nat) : Code :=
  grid ;; .stmt (.set 5 (.num 0)) ;; testFirst 4 [.var 5] (.stmt (.set 5 (.num 1))) ;;
    .stmt (.store 4 [.var 5, .num 1] (.num 7) (.checked 1) skip) ;; show' 2 [.num 1]

example : shown (moved 0) = (.next, [0]) := by decide
example : shown (moved 2) = (.next, [7]) := by decide

/-- A place moved out of, before a loop that makes no turn: the loop's writes never ran, and the
test meets no list. -/
def emptied (before : Code → Code) : Code :=
  pair 2 ;; .stmt (.set 3 (.take 2)) ;; before (count 0 1 0 (fill 2 0 0))

example : shown (emptied id) = (.next, []) := by decide
example : shown (emptied (testFirst 2 [])) = (.fault, []) := by decide

/-- A loop that stops half-way, by the panic of an index out of bounds, has shown the same. -/
def halfway (before : Code → Code) (skip : Nat) : Code :=
  pair 2 ;; .stmt (.set 3 (.copy 2)) ;; before (count 0 1 4 (fill 3 0 skip ;; show' 3 [.var 0]))

example : shown (halfway id 0) = (.panic 1 .index, [0, 1]) := by decide
example : shown (halfway (testFirst 3 []) 1) = (.panic 1 .index, [0, 1]) := by decide

/-! ## A copy in the buffer that a variable holds

`ys = xs`, then `ys[i] = i`, in each turn: the copy goes in the list that `ys` holds from the turn
before, so no turn makes a list. -/

/-- The loop, with `copy` for `ys = xs`. -/
def refilled (copy : Stmt) (skip : Nat) : Code :=
  pair 2 ;; .stmt (.new 3) ;; count 0 1 2 (.stmt copy ;; fill 3 0 skip ;; show' 3 [.num 1]) ;;
    show' 2 [.num 1]

theorem refilled_once : Once [] (fun _ => []) (refilled (.get 3 2 [] .proved) 0)
    (refilled (.refill 3 2 [] .proved) 1) [] := by
  have hpair : Once [] (fun _ => []) (pair 2) (pair 2) [⟨.list, 2, []⟩] :=
    .weaken (F' := []) (G' := [⟨.sole, 2, []⟩]) (by simp) (by simp [Implied])
      (.seq (F' := []) (.stmt rfl rfl (by simp))
        (.seq (F' := []) (.stmt rfl rfl (by simp)) (.stmt rfl rfl (by decide))))
  let F : List Fact := [⟨.sole, 3, []⟩, ⟨.list, 2, []⟩]
  exact .seq hpair (.seq (F' := F) (.stmt rfl rfl (by decide))
    (.seq (F' := []) (.seq (F' := F) (.stmt rfl rfl (by decide)) (.block (.loop
      (.seq (F' := F) (.stmt rfl rfl (by decide))
        (.seq (F' := F) (.ite .skip (.br (by simp)))
          (.seq (F' := F) (.seq (F' := F) (.stmt rfl (by decide) (by decide))
              (.seq (F' := F) (.stmt rfl (by decide) (by decide))
                (.seq (F' := F) (.stmt rfl rfl (by decide)) (.stmt rfl rfl (by decide)))))
            (.stmt rfl rfl (by decide))))))))
      (.refl ⟨rfl, rfl⟩)))

example : shown (refilled (.get 3 2 [] .proved) 0) = (.next, [0, 1, 0]) := by decide
example : shown (refilled (.refill 3 2 [] .proved) 1) = (.next, [0, 1, 0]) := by decide

/-- A buffer that another variable holds too: the copy shows through it. -/
def heldTwice (copy : Stmt) : Code :=
  pair 2 ;; .stmt (.new 3) ;; .stmt (.push 3 [] (.num 5) .proved 0) ;; .stmt (.set 4 (.copy 3)) ;;
    .stmt copy ;; show' 4 [.num 0]

example : shown (heldTwice (.get 3 2 [] .proved)) = (.next, [5]) := by decide
example : shown (heldTwice (.refill 3 2 [] .proved)) = (.next, [0]) := by decide

/-- A variable that holds no list yet. -/
example : shown (pair 2 ;; .stmt (.get 3 2 [] .proved)) = (.next, []) ∧
    shown (pair 2 ;; .stmt (.refill 3 2 [] .proved)) = (.fault, []) := by decide

/-- `kids = kids[0]`, whose source is inside the list that it overwrites. -/
def nested (copy : Stmt) : Code :=
  pair 2 ;; .stmt (.new 4) ;; .stmt (.push 4 [] (.take 2) .proved 0) ;; .stmt copy ;;
    show' 4 [.num 1]

example : shown (nested (.get 4 4 [.num 0] .proved)) = (.next, [0]) := by decide
example : shown (nested (.refill 4 4 [.num 0] .proved)) = (.next, [0]) := by decide

/-- There, releasing what the buffer held before the copy frees the source. -/
example :
    let h : Heap := [some ⟨1, [.ref 1]⟩, some ⟨1, [.ref 2]⟩, some ⟨1, []⟩]
    (release (h.write 0 (some ⟨1, []⟩)) [.ref 1]).cell? 1 = none ∧
      (refill h 0 [.ref 2]).cell? 0 = some ⟨1, [.ref 2]⟩ ∧
      (refill h 0 [.ref 2]).cell? 2 = some ⟨1, []⟩ := by decide

end OnceExamples

end Builds

end Stilt
