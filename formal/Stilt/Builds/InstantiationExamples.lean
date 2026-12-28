import Stilt.Builds.Instantiations

/-!
# Which functions keep their dictionaries: examples

`exchange` calls itself with its parameters exchanged, and `lower` calls itself at a number's type:
each needs two instantiations. `deepen` calls itself at a list of its parameter, and needs more than
any build can make, so it keeps its dictionaries.
-/

namespace Stilt

namespace Builds

namespace Special

namespace Examples

/-- `i64`, `str` and `List<T>`. -/
def int : Arg := .con 0 []
def str : Arg := .con 1 []
def list (a : Arg) : Arg := .con 2 [a]

/-- Function 0 gives a number's size, 1 a string's, and 2 a list's, which asks for its elements'.
Function 3 is a program's own. -/
def withBody (e : Exp) : Prog where
  body
    | 0 => .arg
    | 1 => .add .arg (.lit 100)
    | 2 => .add (.method 0 (.param 0) .arg) (.lit 1000)
    | 3 => e
    | _ => .panic
  impl
    | 0, 0 => some 0
    | 1, 0 => some 1
    | 2, 0 => some 2
    | _, _ => none

/-- `fn exchange<A, B>(n) { if n == 0 { A.size(n) } else { exchange<B, A>(n - 1) } }`. -/
def exchange : Prog := withBody
  (.ite .arg (.call 3 [.param 1, .param 0] (.add .arg (.lit (-1)))) (.method 0 (.param 0) .arg))

/-- `fn lower<T>(n) { if n == 0 { T.size(n) } else { lower<i64>(n - 1) } }`. -/
def lower : Prog := withBody
  (.ite .arg (.call 3 [int] (.add .arg (.lit (-1)))) (.method 0 (.param 0) .arg))

/-- `fn deepen<T>(n) { if n == 0 { T.size(n) } else { deepen<List<T>>(n - 1) } }`. -/
def deepen : Prog := withBody
  (.ite .arg (.call 3 [list (.param 0)] (.add .arg (.lit (-1)))) (.method 0 (.param 0) .arg))

def none : Nat → Bool := fun _ => false

/-- Exchanged three times, the parameters of `exchange<i64, str>` end as `str, i64`. -/
example : run exchange 9 3 (dicts exchange [] [int, str]) 3 = .val 100 ∧
    run exchange 9 3 (dicts exchange [] [int, str]) 2 = .val 0 := by decide

/-- Its instantiations are two, with the methods that they call. -/
example : Reached (exchange.inst none) [(3, [int, str]), (3, [str, int]), (0, []), (1, [])] := by
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [exchange, withBody, Prog.inst, Exp.spec, Arg.subst, substs, Code.of, none, Code.calls,
      int, str] at hj <;> rcases hj with rfl | rfl <;> simp [int, str]

/-- `lower` too has two. -/
example : Reached (lower.inst none) [(3, [str]), (3, [int]), (0, []), (1, [])] := by
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [lower, withBody, Prog.inst, Exp.spec, Arg.subst, substs, Code.of, none, Code.calls,
      int, str] at hj <;> rcases hj with rfl | rfl <;> simp [int, str]

/-- `deepen` at a list nested `n` deep. -/
def nested : Nat → Arg
  | 0 => int
  | n + 1 => list (nested n)

theorem nested_closed (n : Nat) : (nested n).closed = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nested, list, Arg.closed, closedAll, ih]

/-- How deep a list is nested. -/
def depth : Arg → Nat
  | .con 2 [a] => depth a + 1
  | _ => 0

theorem depth_nested (n : Nat) : depth (nested n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nested, list, depth, ih]

/-- **A recursion at a growing type has no finite table**: whatever a build makes, an instantiation
that it holds calls one that it doesn't. -/
theorem grows_without_end :
    ¬ ∃ T, (3, [int]) ∈ T ∧ Reached (deepen.inst none) T := by
  rintro ⟨T, h₀, hT⟩
  have h (n : Nat) : (3, [nested n]) ∈ T := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      refine hT _ ih _ ?_
      simp [deepen, withBody, Prog.inst, Exp.spec, Arg.subst, substs, Code.of, none, Code.calls,
        nested, list]
  have := le_sum (fun i : Inst => (i.2.map depth).sum)
    (h ((T.map fun i : Inst => (i.2.map depth).sum).sum + 1))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, depth_nested] at this
  omega

/-- So its rule refuses it an instantiation: whatever keeps the dictionaries that it must keeps
`deepen`'s. -/
example {keep : Nat → Bool} (h : Keeps deepen keep) : keep 3 = true := by
  refine h 3 3 3 .refl .refl (.fn 3 [list (.param 0)]) ?_ rfl .refl
    ⟨list (.param 0), List.mem_singleton.2 rfl, ?_⟩
  · simp [deepen, withBody, Exp.uses]
  · rintro (⟨i, hi⟩ | hc)
    · cases hi
    · simp [list, Arg.closed, closedAll] at hc

/-- With them, it gives what it should: a list nested twice about a number. -/
example : run deepen 9 3 (dicts deepen [] [int]) 2 = .val 2000 := by decide

end Examples

end Special

end Builds

end Stilt
