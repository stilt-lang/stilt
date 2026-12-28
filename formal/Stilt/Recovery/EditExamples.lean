import Stilt.Recovery.Edits

/-!
# Edits that a command refuses, and what two commands make of each other

A file with two functions `f` and `g` and a trait with a method, and each refusal of
edits.refusals on it. `renamed_onto`, `renamed_first` and `same_text_first` are the cases that
`commands_commute` and `second_edit` leave out.
-/

namespace Stilt.Recovery.Edits

/-- Any function of the text is a hash for these examples. A part's canonical text is its text. -/
def sums : Hashing where
  canon := Node.source
  hash s := s.foldl (fun h c => h * 31#16 + BitVec.ofNat 16 c.toNat) 7#16

def pathOf (n : String) : Addr := ([.name "main", .name n], false)

/-- A function, with its body as a part. -/
def fnNode (n body : String) : Node :=
  .group (some (pathOf n)) [.text s!"fn {n}() -> i64 ".toList,
    .group (some ([.name "main", .name n], true)) [.text body.toList]]

/-- `area` in the trait `Shape`, their texts shortened. -/
def area : Node := .group (some ([.name "main", .name "Shape", .name "area"], false))
  [.text "fn area".toList]

def shape : Node := .group (some (pathOf "Shape"))
  [.text "trait { ".toList, area, .text " }".toList]

def file : Node := .group none [fnNode "f" "{ 1 }", .text "\n\n".toList, fnNode "g" "{ 2 }",
  .text "\n\n".toList, shape, .text "\n".toList]

/-- An address with its current hash is its part, and each other address is refused. -/
example : resolve sums file (pathOf "f") (sums.of (fnNode "f" "{ 1 }")) = .ok [0] ∧
    resolve sums file (pathOf "f") 0 = .error .stale ∧
    resolve sums file (pathOf "h") 0 = .error .noPart ∧
    resolve sums file ([.name "main", .name "Shape", .name "area"], false) (sums.of area) =
      .ok [4, 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A declaration and its body overlap, and so do a trait and its method, which the row of E0705
doesn't mention. -/
example : ¬Apart [0] [0, 1] ∧ ¬Apart [4] [4, 1] ∧ Apart [0] [2] := by decide

/-- **An edit that renames `f` onto `g`**, with `g`'s text, makes the address of `g` ambiguous. So
after it an edit of `g` is refused, which applies before it. -/
theorem renamed_onto :
    let g := fnNode "g" "{ 2 }"
    resolve sums file (pathOf "g") (sums.of g) = .ok [2] ∧
      resolve sums (file.put [0] g) (pathOf "g") (sums.of g) = .error .ambiguous :=
  ⟨rfl, rfl⟩

/-- **The first of two edits of `f` renames it**: the second names no part, and is refused with
E0701 (edits.concurrent-edits). -/
theorem renamed_first :
    let h := sums.of (fnNode "f" "{ 1 }")
    resolve sums file (pathOf "f") h = .ok [0] ∧
      resolve sums (file.put [0] (fnNode "h" "{ 1 }")) (pathOf "f") h = .error .noPart :=
  ⟨rfl, rfl⟩

/-- **The first of two edits of `f` gives it the text that it has**: the second applies too
(edits.concurrent-edits). -/
theorem same_text_first :
    let h := sums.of (fnNode "f" "{ 1 }")
    resolve sums (file.put [0] (fnNode "f" "{ 1 }")) (pathOf "f") h = .ok [0] ∧
      resolve sums (file.put [0] (fnNode "f" "{ 3 }")) (pathOf "f") h = .error .stale :=
  ⟨rfl, rfl⟩

/-- An edit of the method makes the hash of its trait stale. -/
example :
    let new : Node := .group (some ([.name "main", .name "Shape", .name "area"], false))
      [.text "fn new".toList]
    resolve sums (file.put [4, 1] new) (pathOf "Shape") (sums.of shape) = .error .stale := rfl

end Stilt.Recovery.Edits
