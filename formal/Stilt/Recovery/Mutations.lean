import Stilt.Recovery.TotalRecovery

/-!
# The mutation suite's mistakes, and mistakes outside the class

The mutation suite plants a statement at the top of several bodies of a program and expects one
diagnostic for each. `inserted_let` and `inserted_statement` say why that is so for any body:
the statement gives one diagnostic, and nothing after it uses its name. The examples plant the
suite's kinds that the model's language has.

A misspelled local that is used twice is contained too (`misspelled_local`), since a body reports
an unknown name once. Two single mistakes are outside of the class of `Stilt.Recovery.Mistakes`, and
each gives more
than one diagnostic: a wrong type written on a binding (`annotation`), and a declaration whose
name is misspelled (`misspelled`). So "one diagnostic for one mistake" isn't true of every
mistake; it is true of those that keep a type that the error type at most blurs.
-/

namespace Stilt.Recovery

/-- **A `let` planted in front of a body is contained** when it gives one diagnostic, raises
at most the error type, and the body doesn't use its name. -/
theorem inserted_let {E : Env} {Γ : Scope} {w : Option ETy} {k : Bool} {p : Nat} {x : Name}
    {ann : Option TyExpr} {m e : Src} {d : Diag} {l : List (Nat × ETy)}
    (hx : e.avoids x = true) (hl : ∀ s ∈ l, s.2 = .err)
    (h : check E Γ w k (.letIn p x ann m (.unit 0)) = ⟨.unit, l, [d]⟩) :
    Plant E Γ w k (.letIn p x ann m e) e [d] := by
  simp only [check, Res.mk.injEq, List.append_nil, true_and] at h
  exact .insertLet hx rfl (by rw [h.1]; exact hl) h.2

/-- **An expression statement planted in front of a body is contained** when it gives one
diagnostic and raises at most the error type. -/
theorem inserted_statement {E : Env} {Γ : Scope} {w : Option ETy} {k : Bool} {p : Nat}
    {m e : Src} {d : Diag} {l : List (Nat × ETy)} (hl : ∀ s ∈ l, s.2 = .err)
    (h : check E Γ w k (.seq p m (.unit 0)) = ⟨.unit, l, [d]⟩) :
    Plant E Γ w k (.seq p m e) e [d] := by
  simp only [check, Res.mk.injEq, List.append_nil, true_and] at h
  exact .insertStatement rfl (by rw [h.1]; exact hl) h.2

/-! ## The suite's mistakes -/

/-- A program's declarations: a function `total` of an integer, a record `Point` with the field
`x` and the method `len`, and a type `Coin` of two variants. -/
def shop : Env where
  fn f := if f = "total" then .found ⟨[.int .i64], .int .i64, none⟩ else .missing
  const _ := .missing
  type T := if T = "Point" then .found (.record "Point") else .missing
  fields R := if R = "Point" then .found [("x", .int .i64)] else .missing
  variants T := if T = "Coin" then .found [("Heads", []), ("Tails", [.int .i64])] else .missing
  method R m := if R = "Point" ∧ m = "len" then .found ⟨[], .int .i64, none⟩ else .missing
  shows _ := false
  clash x := if x = "i64" then some .primitiveName else none

/-- The mistakes that the suite plants, each with its one diagnostic. -/
def suite : List (Diag × (Src → Src)) :=
  [ -- let planted: str = true
    (⟨2, .mismatch, ""⟩, .letIn 1 "planted" (some (.known .str)) (.bool 2 true)),
    -- let planted = missing
    (⟨2, .unknownName, "missing"⟩, .letIn 1 "planted" none (.var 2 "missing")),
    -- let planted = p.y
    (⟨2, .noField, ""⟩, .letIn 1 "planted" none (.field 2 (.var 2 "p") "y")),
    -- let planted = "text".shout()
    (⟨2, .noMethod, ""⟩, .letIn 1 "planted" none (.method 2 (.str 2 "text") "shout" .nil)),
    -- let planted = p.len(1)
    (⟨2, .arity, ""⟩,
      .letIn 1 "planted" none (.method 2 (.var 2 "p") "len" (.cons (.int 3 1) .nil))),
    -- let planted = "a" + true
    (⟨2, .noOperator, ""⟩, .letIn 1 "planted" none (.add 2 (.str 2 "a") (.bool 3 true))),
    -- let planted: u8 = 256
    (⟨2, .range, ""⟩, .letIn 1 "planted" (some (.known (.int .u8))) (.int 2 256)),
    -- let planted = match coin { Heads => 1 }
    (⟨2, .uncovered, ""⟩, .letIn 1 "planted" none
      (.matchE 2 (.var 2 "coin") (.cons 3 "Heads" [] (.int 4 1) .nil))),
    -- let planted = []
    (⟨2, .undecided, ""⟩, .letIn 1 "planted" none (.nil 2)),
    -- let i64 = 1
    (⟨1, .primitiveName, ""⟩, .letIn 1 "i64" none (.int 2 1)),
    -- p.len()
    (⟨2, .unused, ""⟩, .seq 1 (.method 2 (.var 2 "p") "len" .nil)) ]

/-- The parameters of the body in which the examples plant them. -/
def params : Scope := [("p", .record "Point"), ("coin", .variant "Coin")]

/-- Computes what a planted statement gives. -/
local macro "planted" : tactic => `(tactic|
  simp (config := { decide := true }) [check, checkArgs, checkArms, shop, params, Res.at,
    Res.against, Env.binding, Env.fieldsOf, Env.methodOf, Env.variantsOf, wantsOf, callRes,
    payload, unreachable, uncovered, nextWant, Env.resolve, Args.length, Arms.names, Src.pos,
    ETy.fits, ETy.agree, List.lookup])

/-- Each of the suite's mistakes, in front of any body that uses neither `planted` nor `i64`,
is contained: the body then has the one diagnostic. -/
theorem suite_contained (w : Option ETy) (k : Bool) (e : Src)
    (hp : e.avoids "planted" = true) (hi : e.avoids "i64" = true) :
    ∀ m ∈ suite, Plant shop params w k (m.2 e) e [m.1] := by
  intro m hm
  simp only [suite, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (refine inserted_let (l := []) hp (by simp) ?_; planted; done)
    | (refine inserted_let (l := [(2, .err)]) hp (by simp) ?_; planted; done)
    | (refine inserted_let (l := [(2, .err), (2, .err)]) hp (by simp) ?_; planted; done)
    | (refine inserted_let (l := [(3, .err)]) hp (by simp) ?_; planted; done)
    | (refine inserted_let (l := []) hi (by simp) ?_; planted; done)
    | (refine inserted_statement (l := []) (by simp) ?_; planted; done)

/-! ## A misspelled local -/

/-- `let sum = 5 ⏎ sum + sum`. -/
def summed : Src := .letIn 1 "sum" none (.int 2 5) (.add 4 (.var 3 "sum") (.var 5 "sum"))

/-- The same with one mistake: `let smu = 5`. -/
def mistyped : Src := .letIn 1 "smu" none (.int 2 5) (.add 4 (.var 3 "sum") (.var 5 "sum"))

/-- **A misspelled local is one contained mistake**, however often it is used: two uses have no
declaration, and the body reports the first (errors.unknown-names). -/
theorem misspelled_local :
    Plant shop [] (some (.int .i64)) false mistyped summed
      [⟨3, .unknownName, "sum"⟩, ⟨5, .unknownName, "sum"⟩] ∧
    report [⟨3, .unknownName, "sum"⟩, ⟨5, .unknownName, "sum"⟩] = [⟨3, .unknownName, "sum"⟩] := by
  refine ⟨.here ?_ ?_ ?_, by decide⟩
  · exact .err _
  · exact .err (.err (.err .nil))
  · decide

/-- Two bindings of a primitive type's name are two mistakes, each reported
(errors.primitive-type-bindings). -/
example : report (check shop [] none false
      (.letIn 1 "i64" none (.int 2 1) (.letIn 3 "i64" none (.int 4 2) (.unit 5)))).diags =
    [⟨1, .primitiveName, ""⟩, ⟨3, .primitiveName, ""⟩] := by decide

/-! ## Mistakes outside of the class -/

/-- `let x = 5 ⏎ x + 1`, in a function that returns an `i64`. -/
def counted : Src := .letIn 1 "x" none (.int 2 5) (.add 4 (.var 3 "x") (.int 5 1))

/-- The same with one mistake: `let x: str = 5 ⏎ x + 1`. -/
def annotation : Src :=
  .letIn 1 "x" (some (.known .str)) (.int 2 5) (.add 4 (.var 3 "x") (.int 5 1))

/-- **One mistake can give two diagnostics in its body.** The body without it has none; with a
wrong type written on `x`, the value doesn't fit it (E0311), and the use of `x`, which has the
type written, has no operator (E0317). A written type is trusted, so it isn't the error type. -/
theorem annotation_isnt_contained :
    (check shop [] (some (.int .i64)) false counted).diags = [] ∧
    report (check shop [] (some (.int .i64)) false annotation).diags =
      [⟨2, .mismatch, ""⟩, ⟨4, .noOperator, ""⟩] ∧
    ∀ ds, Plant shop [] (some (.int .i64)) false annotation counted ds → ∀ d, report ds ≠ [d] := by
  refine ⟨by decide, by decide, fun ds h d hd => ?_⟩
  rw [← h.swap.diags (by decide)] at hd
  have hl := congrArg List.length hd
  revert hl
  simp only [List.length_singleton]
  decide

/-- A function without parameters that returns an `i64`, whose body is `e`. -/
def constant (x : Name) (e : Src) : Decl := ⟨x, ⟨0, [], .int .i64, none, e⟩, [], .nowhere⟩

/-- `fn sum() -> i64 { 1 }`, and two functions that call it. -/
def spelled : List Decl :=
  [constant "sum" (.int 1 1), constant "a" (.call 2 "sum" .nil), constant "b" (.call 3 "sum" .nil)]

/-- The same with one mistake: the first function is named `sun`. -/
def misspelled : List Decl :=
  [constant "sun" (.int 1 1), constant "a" (.call 2 "sum" .nil), constant "b" (.call 3 "sum" .nil)]

/-- **One mistake in a declaration can give a diagnostic in every body.** A misspelled name
breaks no declaration, so nothing tells that `sum` was to exist, and every body that uses it
has E0211. A declaration with an error keeps its name; one with a wrong name can't. -/
theorem renamed_isnt_contained :
    reported shop spelled = [] ∧
    reported shop misspelled = [⟨2, .unknownName, "sum"⟩, ⟨3, .unknownName, "sum"⟩] := by
  decide

/-! ## The claim at work -/

/-- Three mistakes in three bodies, one of them deep inside a call, and an error in a fourth
declaration's signature: four diagnostics, each of its own mistake. -/
example :
    let wrong (x : Name) (e : Src) (ds : List Diag) : Decl := ⟨x, ⟨0, [], .err, none, e⟩, ds, .nowhere⟩
    reported shop
      [ wrong "sum" (.int 1 1) [⟨0, .unknownName, "Nope"⟩],
        constant "a" (.letIn 1 "planted" none (.nil 2) (.call 3 "sum" .nil)),
        constant "b" (.add 4 (.call 5 "sum" .nil) (.call 6 "total" (.cons (.str 7 "1") .nil))),
        constant "c" (.ite 8 (.bool 9 true) (.var 10 "missing") (.int 11 2)) ] =
      [⟨0, .unknownName, "Nope"⟩, ⟨2, .undecided, ""⟩, ⟨7, .mismatch, ""⟩,
        ⟨10, .unknownName, "missing"⟩] := by
  decide

end Stilt.Recovery
