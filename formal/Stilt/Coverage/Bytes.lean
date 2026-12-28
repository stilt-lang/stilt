import Stilt.Coverage.Arms

/-!
# An integer type whose every value is an arm

The algorithm takes no set of integers for complete, whatever their type (patterns.algorithm: only
`_` and a binding cover the integers). `u8` has 256 values, so a `match` can name each. Such a
`match` leaves no value, and the algorithm still refuses it, and still takes a `_` after those
arms for one that can match. So `uncovered_iff` and `reachable_value` ask that the arms name fewer
than 256 integers: this file shows that they can't do without it.
-/

namespace Stilt.Coverage

/-- An arm for each value of `u8`. -/
def bytes : List Arm :=
  (List.range 256).map fun n : Nat => { pattern := .int (n : Int), binders := [], guard := none, body := .unit }

/-- The arms leave no value of `u8`. -/
theorem bytes_cover {n : Int} (h : IntTy.u8.Contains n) :
    ∃ a ∈ bytes, a.counts = true ∧ Hits a.pattern (.int n) := by
  have h0 : 0 ≤ n := h.1
  have h1 : n ≤ 255 := h.2
  refine ⟨_, List.mem_map.2 ⟨n.toNat, List.mem_range.2 (by omega), rfl⟩, rfl, ?_⟩
  simp [Hits, Pattern.matchOn, Int.toNat_of_nonneg h0]

-- The proof runs the algorithm over 256 rows, one call inside another.
set_option maxRecDepth 4000 in
/-- **The algorithm refuses them, and takes a `_` after them for an arm that can match.** -/
theorem bytes_refused (D : Decls) :
    uncovered D (.int .u8) bytes = .yes [.other ((List.range 256).map fun n : Nat => .int (n : Int))] ∧
      unreachable D (.int .u8) bytes .wild = false := by
  constructor <;> rfl

end Stilt.Coverage
