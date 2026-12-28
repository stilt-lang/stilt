import Stilt.Inference.Examples
import Stilt.Inference.Options

/-!
# Reads through an `Option`, key paths and holes on the Reference's examples

Each example runs `answer` on a body that a paragraph speaks of or that its tests hold.
-/

namespace Stilt.Inference.Examples

abbrev option : Ty → Ty := Ty.option

/-- The record types of the examples. `Box<T>` is generic, and the others are not. -/
def records : List (Name × RecordDecl) := [
  ("Address", ⟨"Address", [("city", .str), ("codes", .list .i64)], [], []⟩),
  ("Person", ⟨"Person", [("name", .str), ("address", option (.record "Address" []))], [], []⟩),
  ("Order", ⟨"Order", [("customer", option (.record "Person" []))], [], []⟩),
  ("Point", ⟨"Point", [("x", .i64)], [], []⟩),
  ("Shape", ⟨"Shape", [("corner", .record "Point" [])], [], []⟩),
  ("Box", ⟨"Box", [("v", .param "T")], ["T"], []⟩)]

/-- The answer for a body whose parameters are `var`s, checked against `h`. -/
def for' (Γ : List (Name × Ty)) (h : Option Ty) (t : Term) : Answer :=
  answer { items with record := fun R => List.lookup R records } ⟨[], fun _ _ => False, fun _ _ => False, []⟩
    (Γ.map fun p => (p.1, ⟨p.2, true⟩)) (.body noRow .unit) h t

abbrev rec' (R : Name) : Ty := .record R []

/-- `e.f.g…` -/
def fields (e : Term) (fs : List Name) : Term := fs.foldl .field e

/-! ## Fields -/

/-- `order.customer.address.city` reads through two `Option`s and gives one (types.fields-through-option
and types.option-field-types). A field that the type inside doesn't have is an error at the access. -/
example : typed (option .str) (for' [("o", rec' "Order")] none (fields (.var "o") ["customer", "address", "city"])) =
    true := by decide +kernel
example : typed (option .str) (for' [("o", option (option (rec' "Person")))] none (.field (.var "o") "name")) =
    true := by decide +kernel
example : fails (fun | .wrong (.field _ "size") => true | _ => false)
    (for' [("o", rec' "Order")] none (fields (.var "o") ["customer", "size"])) = true := by decide +kernel

/-- `o.codes[0]`, `o.city.len()` and `o + 1` are errors at the operation, whatever is inside the
`Option` (types.only-fields). -/
example : fails (fun | .wrong (.index ..) => true | _ => false)
    (for' [("o", option (rec' "Address"))] none (.index (.field (.var "o") "codes") (int 0))) = true := by decide +kernel
example : fails (fun | .wrong (.len _) => true | _ => false)
    (for' [("o", option (rec' "Address"))] none (.len (.field (.var "o") "city"))) = true := by decide +kernel
example : fails (fun | .wrong (.binary ..) => true | _ => false)
    (for' [("o", option .i64)] none (.binary (.arith .add) (.var "o") (int 1))) = true := by decide +kernel

/-- After `var xs = []` and `let o = Some((xs[0], 1))`, the field of `o.0` has a type that isn't
known there, which is E0312 at the access, though a later `xs.push("s")` decides it. After an
earlier one it is known, and a read of a field that is an `Option` adds no level
(types.option-field-known and types.option-field-types). -/
def openField (before after : Term) : Term :=
  var' "xs" (.list 1 .nil) <| .seq before <|
    let' "o" (some' 2 (.tuple (row [.index (.var "xs") (int 0), int 1]))) <|
      let' "n" (.field (.var "o") "0") <| .seq after (.var "n")
example : fails (fun | .unknown (.field ..) => true | _ => false)
    (for' [] none (openField done (.push "xs" text))) = true := by decide +kernel
example : typed (option .str) (for' [] none (openField (.push "xs" text) done)) = true := by decide +kernel
example : typed (option .str) (for' [("o", option (.record "Box" [.str]))] none (.field (.var "o") "v")) = true := by
  decide +kernel
example : typed (option .str) (for' [("o", option (.record "Box" [option .str]))] none (.field (.var "o") "v")) =
    true := by decide +kernel

/-! ## Places -/

/-- `s.corner.x = 1` changes a field of a `Shape`, and with `s: Option<Shape>` it is E0401 at
`s.corner`, which is no place, so no part of it is one (types.option-field-not-place). -/
def shift : Term := .assign (fields (.var "s") ["corner", "x"]) (int 1)
example : typed .unit (for' [("s", rec' "Shape")] none shift) = true := by decide +kernel
example : fails (fun | .notPlace (.field (.var "s") "corner") => true | _ => false)
    (for' [("s", option (rec' "Shape"))] none shift) = true := by decide +kernel

/-- A read through an `Option` inside an index doesn't count: `xs[[o.x].len()] = 9` assigns to an
element of `xs` (types.option-field-not-place). -/
example : typed .unit (for' [("xs", .list .i64), ("o", option (rec' "Point"))] none
    (.assign (.index (.var "xs") (.len (.list 1 (row [.field (.var "o") "x"])))) (int 9))) = true := by decide +kernel

/-! ## Key paths -/

/-- `.customer.address.city`. -/
def city : Term := .key 1 2 noRow "it" [.field "customer", .field "address", .field "city"]

/-- `let city: fn(Order) -> Option<str> = .customer.address.city` reads its fields through each
`Option`, and as a `fn(Order) -> str` it is a mismatch (types.option-key-paths). -/
def fnOf (τ r : Ty) : Ty := .fn [(.let, τ)] r noRow
example : typed (fnOf (rec' "Order") (option .str)) (for' [] (some (fnOf (rec' "Order") (option .str))) city) = true := by
  decide +kernel
example : fails (fun | .mismatch .. => true | _ => false)
    (for' [] (some (fnOf (rec' "Order") .str)) city) = true := by decide +kernel

/-- `let get = .x` has no expected type, and the final `.x` of a function that returns an `i64` has
another than a function's: each is E0324 at the key path (expressions.key-paths). -/
def keyX : Term := .key 1 2 noRow "it" [.field "x"]
example : fails (fun | .noFunction _ => true | _ => false) (for' [] none (let' "get" keyX done)) = true := by decide +kernel
example : fails (fun | .noFunction _ => true | _ => false) (for' [] (some .i64) keyX) = true := by decide +kernel

/-! ## Holes -/

/-- `?.len()` calls `len` on a hole, whose type isn't known there, and `?..3` is a range from a
hole, which takes the type of the other bound (types.hole-before-dot). -/
example : fails (fun | .unknown (.hole 5) => true | _ => false) (for' [] (some .i64) (.len (.hole 5))) = true := by
  decide +kernel
example : typed .unit (for' [] none (.range "_" false (.hole 5) (int 3) done)) = true := by decide +kernel

/-- `let x = ?` is E0312 at the hole, and `let x: u8 = ?` is valid: a hole takes the type its context
expects (declarations.typed-holes). -/
example : undecided [5] (for' [] none (let' "x" (.hole 5) done)) = true := by decide +kernel
example : typed (.int .u8) (for' [] none (.bind false "x" (some (.int .u8)) (.hole 5) (.var "x"))) = true := by
  decide +kernel

end Stilt.Inference.Examples
