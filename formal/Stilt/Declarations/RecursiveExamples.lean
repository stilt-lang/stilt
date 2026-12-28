import Stilt.Declarations.Recursive

/-!
# Recursive types on the Reference's examples
-/

namespace Stilt.Declarations.Examples

def record (R : Name) (typeParams : List Name) (fields : List (Name × Ty)) : RecordDecl :=
  ⟨R, fields, typeParams, []⟩

def program (records : List RecordDecl) : Decls := ⟨records, [], [], [], [], [], [], []⟩

abbrev named (R : Name) : Ty := .record R []
abbrev option (τ : Ty) : Ty := .variant "Option" [τ]

/-- `type Link = { value: i64, next: Link }` is E0309, and `next: Option<Link>` and `next: List<Link>`
are valid, as is a function that gives one (declarations.recursive-types). -/
example : (program [record "Link" [] [("value", .i64), ("next", named "Link")]]).selfHolding = ["Link"] := by
  decide +kernel
example : (program [record "Link" [] [("next", option (named "Link"))],
    record "Tree" [] [("children", .list (named "Tree"))],
    record "Lazy" [] [("make", .fn [] (named "Lazy") .pure)]]).selfHolding = [] := by decide +kernel

/-- `Left` and `Right` contain one another, through a tuple: one error, at the last. -/
example : (program [record "Left" [] [("right", .tuple [.i64, named "Right"])],
    record "Right" [] [("left", named "Left")]]).selfHolding = ["Right"] := by decide +kernel

/-- Through the argument of a generic record: `second: Holder<Shelf>`, where `Holder<T>` has a field
of type `T`, and `Box<Box<Crate>>`. A record whose fields don't hold its parameter, as
`Mark<T> = { n: i64 }`, passes nothing on. -/
example : (program [record "Holder" ["T"] [("item", .param "T"), ("count", .i64)],
    record "Shelf" [] [("first", .record "Holder" [.i64]), ("second", .record "Holder" [named "Shelf"])],
    record "Crate" [] [("inner", .record "Holder" [.record "Holder" [named "Crate"]])]]).selfHolding =
      ["Shelf", "Crate"] := by decide +kernel
example : (program [record "Mark" ["T"] [("n", .i64)],
    record "User" [] [("mark", .record "Mark" [named "User"])]]).selfHolding = [] := by decide +kernel

/-- `type Deep<T> = { next: Deep<List<T>> }` contains a `Deep` at other arguments, without end. -/
example : (program [record "Deep" ["T"] [("next", .record "Deep" [.list (.param "T")])]]).selfHolding = ["Deep"] := by
  decide +kernel

/-- A group that contains another is a group of its own: `Outer`, then `Wrapped`. -/
example : (program [record "Inner" [] [("outer", named "Outer")], record "Outer" [] [("inner", named "Inner")],
    record "Wrapper" [] [("wrapped", named "Wrapped"), ("inner", named "Inner")],
    record "Wrapped" [] [("wrapper", named "Wrapper")]]).selfHolding = ["Outer", "Wrapped"] := by decide +kernel

end Stilt.Declarations.Examples
