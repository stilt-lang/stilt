import Stilt.Staging.MetaEnds
import Stilt.Staging.MetaTyped

/-!
# Macros that expand, raise and are stopped

`sum!(a, b, c)` folds its parts into `0 + a + b + c`, and raises when it has none. A macro that
calls itself for ever is stopped by its frames, and a loop past the budget by its steps, one step
over and not at it (macros.step-limits). A quote that names a local of the macro, or one that
binds a name without a mark, isn't resolved (macros.quote-hygiene).
-/

namespace Stilt.Staging.MetaExamples

open Meta

private def add (a b : Expr) : Expr := .op (.arith .add .i64) [a, b]

/-- `quote { $total + $part }`. -/
private def plus : Term := .quote ["$t", "$p"] (fun _ => add (.var "$t") (.var "$p")) [.var "total", .var "p"]

private def sum : Fn where
  name := "sum"
  params := ["parts"]
  body := .ite (.native .less [.int 0, .native .len [.var "parts"]])
    (.loop "total" "p" (.quote [] (fun _ => .int 0) []) (.var "parts") plus)
    (.raise (.str "sum! takes one expression or more"))

private def codes (xs : List Name) : Val := .list (xs.map fun x => .code (.var x))

example : runMacro [] 1 20 sum [codes ["a", "b"]] =
    some (.val (.code (add (add (.int 0) (.var "a")) (.var "b"))), maxSteps - 5) := rfl

/-- The error that it raises is E0225. -/
example : (runMacro [] 1 20 sum [codes []]).map Prod.fst =
    some (.raised (.str "sum! takes one expression or more")) := rfl

/-- Two natives, the body and two turns are five steps: with five the macro ends, and with four
it is stopped (E0226). -/
example : ((runMacro [] 1 20 sum [codes ["a", "b"]] 5).map Prod.fst =
      some (.val (.code (add (add (.int 0) (.var "a")) (.var "b"))))) ∧
    (runMacro [] 1 20 sum [codes ["a", "b"]] 4).map Prod.fst = some (.stopped .steps) := ⟨rfl, rfl⟩

/-- `fn forever() -> meta.Expr { forever() }`. -/
private def forever : Fn := ⟨"forever", [], .call "forever" []⟩

example : (runMacro [forever] 1 20 forever [] 10 5).map Prod.fst = some (.stopped .frames) ∧
    (runMacro [forever] 1 20 forever [] 5 10).map Prod.fst = some (.stopped .steps) := ⟨rfl, rfl⟩

/-- An index out of a list's bounds panics, which stops the run. -/
example : (runMacro [] 1 20 ⟨"m", ["parts"], .native .get [.var "parts", .int 3]⟩ [codes ["a"]]).map
    Prod.fst = some (.stopped .panic) := rfl

/-- The least `i64` is spliced as one literal, with its sign (macros.literal-splices). -/
example : (runMacro [] 1 20 ⟨"m", [], .quote ["$n"] (fun _ => .var "$n") [.int IntTy.i64.min]⟩ []).map
    Prod.fst = some (.val (.code (.int IntTy.i64.min))) := rfl

private theorem plus_resolved : Resolved ["$t", "$p"] fun _ => add (.var "$t") (.var "$p") where
  free _ x h := by
    simp only [add, Expr.free, exprsFree, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> simp
  binds _ _ _ _ := rfl

/-- `sum!` is typed, from a list of code to code. -/
example : Typed [] [("parts", .list .code)] sum.body .code :=
  .ite (.native .less rfl (by
      intro q hq
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .int
      · exact .native (.len (τ := .code)) rfl (by
          intro q hq
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq; exact .var rfl)))
    (.loop (.quote (τs := []) ⟨fun _ _ h => (by cases h), fun _ _ _ _ => rfl⟩ rfl rfl (by simp) (by simp))
      (.var rfl) (.quote (τs := [.code, .code]) plus_resolved rfl rfl
        (by intro τ hτ; simp at hτ; subst hτ; rfl) (by
          intro q hq
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> exact .var rfl)))
    (.raise .str)

/-- `let n = 3; quote { n }` names a local of the macro's own code (E0211). -/
example : ¬Resolved [] fun _ => .var "n" := fun h => by
  have := h.free 0 "n" rfl
  cases this

/-- A quote whose `tmp` had no mark would capture a part that names it. -/
example : ¬Resolved ["$e"] fun _ => .letIn "tmp" .i64 (.int 0) (.var "$e") := fun h => by
  have := h.binds 0 [("$e", .var "tmp")] rfl (by
    intro p hp z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    have : "tmp" = z := by simpa [Expr.free] using hz
    subst this
    unfold Unmarked; decide +kernel)
  revert this; decide +kernel

/-- `[$xs]`, a list spliced as one element, has no type (E0311, macros.spreads). -/
theorem list_not_spliced {S : Sigs} {code : Nat → Expr} {hs : List Name} {τ : MTy} :
    ¬Typed S [("xs", .list .int)] (.quote hs code [.var "xs"]) τ := by
  intro h
  cases h with
  | @quote _ _ _ _ τs _ _ hl hsp h =>
    match τs, hl with
    | [σ], _ =>
      have hx := h (.var "xs", σ) (by simp)
      cases hx with
      | var hx =>
        cases hx
        cases hsp _ (List.mem_singleton.2 rfl)

end Stilt.Staging.MetaExamples
