import Stilt.Staging.MetaEnds
import Stilt.Staging.MetaTyped

/-!
# Macros that expand, raise and are stopped

`sum!(a, b, c)` folds its parts into `0 + a + b + c`, and raises when it has none. A macro that
calls itself for ever is stopped by its frames, and a loop past the budget by its steps, one step
over and not at it (macros.step-limits). A quote that names a local of the macro, or one that
binds a name without a mark, isn't resolved (macros.quote-hygiene). A name of the user's, spliced as
a binding, binds the user's variable, and one from `fresh` binds only itself
(macros.tokens-and-code).
-/

namespace Stilt.Staging.MetaExamples

open Meta

private def add (a b : Expr) : Expr := .op (.arith .add .i64) [a, b]

/-- `quote { $total + $part }`. -/
private def plus : Term := .quote ["$t", "$p"] (fun _ _ => add (.var "$t") (.var "$p")) [.var "total", .var "p"]

private def sum : Fn where
  name := "sum"
  params := ["parts"]
  body := .ite (.native .less [.int 0, .native .len [.var "parts"]])
    (.loop "total" "p" (.quote [] (fun _ _ => .int 0) []) (.var "parts") plus)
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
example : (runMacro [] 1 20 ⟨"m", [], .quote ["$n"] (fun _ _ => .var "$n") [.int IntTy.i64.min]⟩ []).map
    Prod.fst = some (.val (.code (.int IntTy.i64.min))) := rfl

private theorem plus_resolved : Resolved ["$t", "$p"] fun _ _ => add (.var "$t") (.var "$p") where
  dollar := by decide
  free _ _ x h := by
    simp only [add, Expr.free, exprsFree, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> simp
  binds _ _ _ h := by cases h
  holes _ _ _ := rfl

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
    (.loop (.quote (τs := []) ⟨by simp, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ => rfl⟩ rfl rfl (by simp) (by simp))
      (.var rfl) (.quote (τs := [.code, .code]) plus_resolved rfl rfl
        (by intro τ hτ; simp at hτ; subst hτ; rfl) (by
          intro q hq
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> exact .var rfl)))
    (.raise .str)

/-- `let n = 3; quote { n }` names a local of the macro's own code (E0211). -/
example : ¬Resolved [] fun _ _ => .var "n" := fun h => by
  have := h.free 0 [] "n" rfl
  simp at this

/-- A quote whose `tmp` had no mark would capture a part that names it. -/
example : ¬Resolved ["$e"] fun _ _ => .letIn "tmp" .i64 (.int 0) (.var "$e") := fun h => by
  rcases h.binds 0 [] "tmp" (by simp [binds]) with h | ⟨y, _, h⟩
  · cases h
  · have := congrArg String.toList h
    rw [mark_toList] at this
    have : '#' ∈ "tmp".toList := this ▸ by simp
    revert this; decide

/-- `fn with(x: meta.Name, e: meta.Expr, body: meta.Expr) -> meta.Expr { quote { let $x = $e; $body } }`:
a name that a macro splices as a binding is the quote's to bind. -/
private def bindTo (k : Nat) : List Name → Expr
  | [x] => .letIn x .i64 (.var "$e") (.letIn (mark k "tmp") .i64 (.int 0) (.var "$body"))
  | _ => .unit

private def withName : Fn where
  name := "with"
  params := ["x", "e", "body"]
  body := .quote ["$x", "$e", "$body"] bindTo [.var "x", .var "e", .var "body"]

private theorem bindTo_resolved : Resolved ["$x", "$e", "$body"] bindTo where
  dollar := by decide
  free k xs x h := by
    unfold bindTo at h
    split at h
    · simp only [Expr.free, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, false_or] at h
      rcases h with rfl | ⟨_, _, rfl⟩ <;> simp
    · cases h
  binds k xs x h := by
    unfold bindTo at h
    split at h
    · simp only [binds, List.nil_append, List.mem_cons, List.append_nil, List.not_mem_nil, or_false] at h
      exact h.imp List.mem_singleton.2 fun h => ⟨"tmp", by unfold Written; decide, h⟩
    · cases h
  holes k xs h := by
    unfold bindTo
    split
    · rename_i y
      have hy := h y (List.mem_singleton.2 rfl)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      have hm : ∀ z ∈ ["$x", "$e", "$body"], z ≠ mark k "tmp" := fun z hz he => by
        have hz' : ∀ z ∈ ["$x", "$e", "$body"], '#' ∉ z.toList := by decide
        exact hz' z hz (by rw [he, mark_toList]; simp)
      simp [hygienic, own, blank, Expr.free, Ne.symm hy.1, Ne.symm hy.2.1, Ne.symm hy.2.2,
        hm "$x" (by simp), hm "$e" (by simp), hm "$body" (by simp)]
    · rfl

/-- `with!(y, 1, y + z)` binds the user's `y` in the user's body, and its own `tmp` hides nothing. -/
example : (runMacro [] 1 20 withName [.name "y", .code (.int 1), .code (add (.var "y") (.var "z"))]).map Prod.fst =
    some (.val (.code (.letIn "y" .i64 (.int 1) (.letIn "tmp##" .i64 (.int 0) (add (.var "y") (.var "z")))))) := rfl

/-- `fn hide(e: meta.Expr) -> meta.Expr { let x = meta.fresh("y"); quote { let $x = 1; $e } }`. -/
private def hide : Fn where
  name := "hide"
  params := ["e"]
  body := .letE "x" (.fresh (.str "y")) (.quote ["$x", "$e", "$body"] bindTo [.var "x", .int 1, .var "e"])

/-- `hide!(y)` binds a fresh name whose text is `y`, and the user's `y` is the user's. -/
example : (runMacro [] 1 20 hide [.code (.var "y")]).map Prod.fst = some (.val (.code
    (.letIn (freshName 1 (maxSteps - 2) "y") .i64 (.int 1) (.letIn "tmp##" .i64 (.int 0) (.var "y"))))) ∧
    textOf (freshName 1 (maxSteps - 2) "y") = "y" ∧ freshName 1 (maxSteps - 2) "y" ≠ "y" :=
  ⟨rfl, text_fresh _ _ _, fun h => (written_apart (k := 1) (x := "y") (by unfold Written; decide)).fresh _ _ h.symm⟩

/-- What a user's name in the body means after the quote is what it meant before it, unless the
macro spliced that name as a binding. -/
example {x y : Name} {e b : Expr} (hx : Written x) (hy : Written y) (h : x ≠ y) (hb : b.free x = true) :
    (fill (["$x", "$e", "$body"].zip [.var y, e, b]) (bindTo 1 [y])).free x = true :=
  (quote_hides_none (xs := [y]) (cs := [.var y, e, b]) bindTo_resolved (fun z hz => by
      cases List.mem_singleton.1 hz; exact (written_apart (k := 1) hy).hole) rfl (written_apart hx)
    (by simpa using h)).2 ⟨"$body", b, rfl, by
      have : mark 1 "tmp" ≠ "$body" := by decide
      have hy' : y ≠ "$body" := fun h => hy.2 (by rw [h]; decide)
      simp [bindTo, Expr.free, this, hy'], hb⟩

/-- `[$xs]`, a list spliced as one element, has no type (E0311, macros.spreads). -/
theorem list_not_spliced {S : Sigs} {code : Nat → List Name → Expr} {hs : List Name} {τ : MTy} :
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
