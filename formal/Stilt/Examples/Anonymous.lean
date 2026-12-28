import Stilt.Run.Checks

/-!
# Anonymous records

The checks of `Decls.AnonymousRecords` on `{ age: i64, name: str }`: the declaration in the
alphabetical order of the names is accepted, and one that keeps another written order isn't, nor
are two declarations of the same fields, one without a field, or a trait impl for one
(records.anonymous-types, records.field-order and records.no-home).
-/

namespace Stilt.Examples.Anonymous

private def person : RecordDecl := ⟨"{ age: i64, name: str }", [("age", .int .i64), ("name", .str)], [], []⟩
private def swapped : RecordDecl := ⟨"{ name: str, age: i64 }", [("name", .str), ("age", .int .i64)], [], []⟩

private def decls (rs : List RecordDecl) : Decls := ⟨rs, [], [], [], [], [], [], []⟩

example : (decls [person]).AnonymousRecords := by decide +kernel

/-- records.field-order: the written order isn't part of the type. -/
example : ¬ (decls [swapped]).AnonymousRecords := by decide +kernel

example : ¬ (decls [person, swapped]).AnonymousRecords := by decide +kernel

/-- records.anonymous-types: `{}` is no type. -/
example : ¬ (decls [⟨"{ }", [], [], []⟩]).AnonymousRecords := by decide +kernel

/-- records.no-home: an anonymous type takes no impl of a trait. -/
example : ¬ { decls [person] with traitImpls :=
    [⟨"Show", .record "{ age: i64, name: str }", [], [], []⟩] }.AnonymousRecords := by decide +kernel

end Stilt.Examples.Anonymous
