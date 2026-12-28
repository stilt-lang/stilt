import Stilt.Names.Stable
import Stilt.Names.Uses

/-!
# Programs whose names the rules accept and reject

Each example is a small program, with what its paths name computed by `resolve`. The last
section holds the programs in which an added item breaks or changes a path of another
module, which both implementations agree with: they show where the conditions of
`Stilt.Names.Stable` come from.
-/

namespace Stilt.Names.ScopeExamples

/-- An item of the examples, which hold no declaration. -/
def item (name : String) (kind : Kind) (isPub : Bool := true) : Item Unit :=
  ⟨name, kind, isPub, ()⟩

/-- A part of the prelude: the trait `Eq`, the type `Option` with its variants, and `print`
(program.contents). -/
def std : Modules Unit :=
  [⟨prelude, [item "Eq" .trait, item "Option" .type, item "Some" .variant,
      item "None" .variant, item "print" .fn], []⟩,
   ⟨["std", "io"], [item "read_line" .fn], []⟩]

/-- The checks of a module, decided. -/
instance (P : Modules Unit) (m : Module Unit) : Decidable (m.Ok P) :=
  decidable_of_iff
    (m.items.Pairwise (fun i j => ¬(i.name = j.name ∧ i.space = j.space)) ∧
      m.uses.Pairwise (fun u v => u.getLast? ≠ v.getLast?) ∧
      (∀ u ∈ m.uses, ∀ i ∈ m.items, i.space = .value → u.getLast? ≠ some i.name) ∧
      (m.name ≠ prelude → ∀ i ∈ m.items, ∀ j ∈ P.items prelude,
        ¬(i.name = j.name ∧ i.space = j.space)) ∧
      (∀ u ∈ m.uses, ∀ j ∈ P.items prelude, j.space = .value →
        u.getLast? ≠ some j.name) ∧
      (∀ u ∈ m.uses, u ≠ [] ∧ P.isNamespace u = true))
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-! ## Paths -/

/-- A module `a` with a child `a.b`, and `main`, which imports `a` and `std`. -/
def children : Modules Unit :=
  std ++ [⟨["a"], [item "g" .fn, item "secret" .fn false], []⟩,
    ⟨["a", "b"], [item "f" .fn], []⟩,
    ⟨["main"], [item "main" .fn], [["a"], ["std"]]⟩]

/-- The module `main` of `children`. -/
def childrenMain : Module Unit := ⟨["main"], [item "main" .fn], [["a"], ["std"]]⟩

example : childrenMain.Ok children := by decide
/-- After `use a`, `a.b.f` names the item of the child module (program.child-modules). -/
example : resolve children childrenMain [] .value ["a", "b", "f"] =
    .item ["a", "b"] (item "f" .fn) [] := by decide
/-- After `use std`, `std.io.read_line` needs no other import (program.import-clashes). -/
example : resolve children childrenMain [] .value ["std", "io", "read_line"] =
    .item ["std", "io"] (item "read_line" .fn) [] := by decide
/-- Another module's private item is E0213 (program.visibility). -/
example : resolve children childrenMain [] .value ["a", "secret"] = .hidden := by decide
/-- An imported module's function without its module is E0211 (program.qualified-names). -/
example : resolve children childrenMain [] .value ["g"] = .unknown := by decide
/-- A module reaches no other through a third one's imports (program.child-modules). -/
example : resolve children childrenMain [] .value ["a", "std", "io"] = .unknown := by decide

/-! ## Programs that the checks reject -/

/-- `use x.log` and `use y.log`: the name `log` would mean both (E0208,
program.import-clashes). -/
def twoLogs : Modules Unit :=
  std ++ [⟨["x", "log"], [item "f" .fn], []⟩, ⟨["y", "log"], [item "f" .fn], []⟩]

/-- The module that imports both. -/
def twoLogsMain : Module Unit := ⟨["main"], [], [["x", "log"], ["y", "log"]]⟩

example : ¬twoLogsMain.Ok twoLogs := by decide
example : Binds twoLogs twoLogsMain .value "log" (.module ["x", "log"]) ∧
    Binds twoLogs twoLogsMain .value "log" (.module ["y", "log"]) :=
  ⟨.use (by decide) (by decide) rfl, .use (by decide) (by decide) rfl⟩
/-- Importing the parent of one of them reaches both. -/
def twoLogsFixed : Module Unit := ⟨["main"], [], [["x"], ["y", "log"]]⟩
example : twoLogsFixed.Ok twoLogs ∧
    resolve twoLogs twoLogsFixed [] .value ["x", "log", "f"] =
      .item ["x", "log"] (item "f" .fn) [] ∧
    resolve twoLogs twoLogsFixed [] .value ["log", "f"] =
      .item ["y", "log"] (item "f" .fn) [] := by decide

/-- A module can declare a variant `Eq` beside the prelude's trait, but no variant `Some`,
and it can't bind `print` with a `use` (E0209, program.prelude-names). -/
example : (⟨["main"], [item "Eq" .variant], []⟩ : Module Unit).Ok std ∧
    ¬(⟨["main"], [item "Some" .variant], []⟩ : Module Unit).Ok std ∧
    ¬(⟨["main"], [], [["a", "print"]]⟩ : Module Unit).Ok
      (std ++ [⟨["a", "print"], [], []⟩]) := by decide

/-- With a local named after an import, `log.f` would be a member of the local, so the local
is E0207 (program.one-value-namespace). -/
example : resolve twoLogs twoLogsFixed ["log"] .value ["log", "f"] = .local ["f"] ∧
    ¬LocalsOk twoLogsFixed ["log"] :=
  ⟨by decide, fun h => h "log" (by simp) ["y", "log"] (by decide) (by decide)⟩

/-! ## Names that change

`None.unwrap_or(1)` calls a method of the prelude's `None`. The module may declare a type
`None`, since the prelude's is a variant, and the path is then read in the type namespace
first: it names a member of the module's own type. So the prelude's item of the other
namespace keeps its meaning only where no member follows its name
(program.prelude-namespaces, declarations.name-lookup). -/

/-- `type None = …`, beside the prelude's variant `None`. -/
def ownNone : Module Unit := ⟨["main"], [item "None" .type], []⟩

example : ownNone.Ok std := by decide
example : resolve std ⟨["main"], [], []⟩ [] .value ["None", "unwrap_or"] =
    .item prelude (item "None" .variant) ["unwrap_or"] := by decide
example : resolve std ownNone [] .value ["None", "unwrap_or"] =
    .item ["main"] (item "None" .type) ["unwrap_or"] := by decide
/-- Alone, `None` is still the prelude's (program.prelude-namespaces). -/
example : resolve std ownNone [] .value ["None"] =
    .item prelude (item "None" .variant) [] := by decide

/-- A dependency `geo` whose constant `Origin` another package calls a method of. -/
def geo : Modules Unit :=
  std ++ [⟨["geo"], [item "Point" .type, item "Origin" .const], []⟩,
    ⟨["geo", "text"], [item "show" .fn], []⟩]

/-- The module that uses it. -/
def user : Module Unit := ⟨["main"], [], [["geo"]]⟩

/-- An added `pub` type `Origin`, which needs only a new minor version, makes the path name
a member of the type, with no error when the type has it. So a minor change can change what
a dependent means, and not only whether it checks: `shadowed_constant` proves it. -/
theorem added_type_is_silent :
    resolve geo user [] .value ["geo", "Origin", "norm"] =
        .item ["geo"] (item "Origin" .const) ["norm"] ∧
      resolve (geo.addItem ["geo"] (item "Origin" .type)) user [] .value
        ["geo", "Origin", "norm"] = .item ["geo"] (item "Origin" .type) ["norm"] := by
  decide

/-- An added function `text` hides the module `geo.text` when it is `pub`, and a private one
hides nothing, so a change that is no part of the API breaks no dependent
(versions.outside-api, program.child-modules, program.visibility). -/
theorem added_function_hides :
    let show_ (P : Modules Unit) := resolve P user [] .value ["geo", "text", "show"]
    show_ geo = .item ["geo", "text"] (item "show" .fn) [] ∧
      show_ (geo.addItem ["geo"] (item "text" .fn)) = .wrongKind ∧
      show_ (geo.addItem ["geo"] (item "text" .fn false)) =
        .item ["geo", "text"] (item "show" .fn) [] := by
  decide

/-- Nor does an added private type of the name of a `pub` constant take the constant's
members. -/
theorem added_private_type_unseen :
    resolve (geo.addItem ["geo"] (item "Origin" .type false)) user [] .value
      ["geo", "Origin", "norm"] = .item ["geo"] (item "Origin" .const) ["norm"] := by
  decide

end Stilt.Names.ScopeExamples
