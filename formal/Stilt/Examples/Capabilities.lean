import Stilt.Capabilities.Theorem

/-!
# Capabilities and their limits

facts.capabilities on a few declarations: `load` reads a file, with a native of `fs`, `twice` calls
`load`, `apply` calls a function value it is given, and `now` reads the clock. `twice` has `fs`, and
`apply` has nothing. `without fs` rejects `main` when it names `twice`, called or as a value, or
writes a closure literal that reads a file, and accepts it when it calls `apply` or `now`; and the
runs show that what the limit forbids is a request the world records.
-/

namespace Stilt.Examples.Capabilities

private def io : Row := ⟨true, none, [], [], none⟩
private def ask (c : Cap) (request : String) : Expr :=
  .op (.world (.native c)) [.op (.str request) []]
private def fn (name : Name) (params : List Param) (body : Expr) : FnDecl :=
  ⟨name, [], [], params, .str, io, body, {}⟩
private def call (f : Name) (args : List Arg) : Expr := .call (.fnRef f [] []) args .str
private def reader : Expr := .closure [] .str io (ask .fs "b.txt")

private def decls : Decls :=
  ⟨[], [], [
    fn "load" [] (ask .fs "a.txt"),
    fn "twice" [] (.seq (call "load" []) (call "load" [])),
    fn "apply" [⟨.let, "g", .fn [] .str io, none⟩] (.call (.var "g") [] .str),
    fn "now" [] (ask .clock "now")],
    [], [], [], [], []⟩

example : (decls.caps .fs, decls.caps .clock, decls.caps .net) = (["load", "twice"], ["now"], []) := by
  decide

/-- `main` limited by `without fs`, or by nothing. -/
private def program (caps : List Cap) (body : Expr) : Program := ⟨decls, body, io, { caps }, {}⟩

/-- facts.without: a function that has the fact, called or used as a value, and a closure literal
whose body holds a site, are beyond the limit; a function without it isn't, nor is a call through
a function value (facts.calls-through-function-values). -/
example : ¬ (program [.fs] (call "twice" [])).CapLimited ∧
    ¬ (program [.fs] (.letIn "f" (.fn [] .str io) (.fnRef "twice" [] []) .unit)).CapLimited ∧
    ¬ (program [.fs] (call "apply" [.value reader])).CapLimited ∧
    (program [.fs] (call "now" [])).CapLimited ∧
    (program [.clock] (call "twice" [])).CapLimited ∧
    (program [.fs] (call "apply" [.value (.fnRef "now" [] [])])).CapLimited := by decide

/-- What a run of `main` asked of the outside, the last request first. -/
private def asked (body : Expr) : Option (List (Cap × String)) :=
  ((program [] body).runCopy 10).world.map World.asked

example : asked (call "twice" []) = some [(.fs, "a.txt"), (.fs, "a.txt")] ∧
    asked (call "apply" [.value reader]) = some [(.fs, "b.txt")] ∧
    asked (call "now" []) = some [(.clock, "now")] := by decide

/-- The outside's answer is what the native gives. -/
example : (match (program [] (call "load" [])).run Copy.memory ([], { answers := ["text"] }) 10 with
    | .done v _ => v.shown false
    | _ => "") = "text" := by decide

end Stilt.Examples.Capabilities
