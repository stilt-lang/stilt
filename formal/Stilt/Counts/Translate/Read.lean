import Stilt.Counts.Translate.Types

/-!
# Values of the calculus as trees

A string is an object of its bytes in UTF-8, as in a build, and an integer of any type is a word
that wraps to it. `decode` reads a tree as a value of a type, and `encode` gives the tree of a value
that an operation makes. So an operation of the calculus on values read whole is an instruction of
the machine (`applied`).
-/

namespace Stilt

namespace Counts

namespace Translate

/-! ## Strings -/

/-- The bytes of a string in UTF-8. -/
def bytes (s : String) : List Tree := s.toByteArray.data.toList.map fun b => .num (.ofNat b.toNat)

/-- The byte that a tree is. -/
def byteOf : Tree → UInt8
  | .num n => .ofNat n.toInt.toNat
  | .node _ => 0

/-- The string of these bytes, when they are one's. -/
def string (ts : List Tree) : String := (String.fromUTF8? ⟨(ts.map byteOf).toArray⟩).getD ""

theorem byte_num (b : UInt8) : byteOf (.num (.ofNat b.toNat)) = b := by
  simp only [byteOf]
  rw [Int64.toInt_ofNat_of_lt (Nat.lt_trans b.toNat_lt (by decide))]; simp

/-- A string is read back from its bytes. -/
theorem string_bytes (s : String) : string (bytes s) = s := by
  have h₁ : ((bytes s).map byteOf).toArray = s.toByteArray.data := by
    simp only [bytes, List.map_map]
    rw [show byteOf ∘ (fun b : UInt8 => Tree.num (.ofNat b.toNat)) = id from funext byte_num]
    simp
  have h₂ : s.toByteArray.IsValidUTF8 := s.isValidUTF8
  simp only [string, h₁]
  show (String.fromUTF8? s.toByteArray).getD "" = s
  unfold String.fromUTF8?
  rw [dite_eq_left h₂]; rfl

theorem bytes_inj {s t : String} (h : bytes s = bytes t) : s = t := by
  rw [← string_bytes s, h, string_bytes]

/-! ## Reading a tree at a type -/

/-- The types of the parts of a value of the type `σ`, whose parts are `ts`. A variant's first part
is its position, and a function's is its number. -/
def partTypes (D : Known) (σ : Ty) (ts : List Tree) : List Ty :=
  match σ with
  | .list τ => List.replicate ts.length τ
  | .variant T args => match ts with
    | .num k :: _ => match (D.variant? T).bind fun d => (d.ctorsAt args)[k.toInt.toNat]? with
      | some c => .i64 :: c.2
      | none => []
    | _ => []
  | .fn .. => match ts with
    | .num k :: _ => match D.codes[k.toInt.toNat - 1]? with
      | some L => .i64 :: L.caps.map (·.2)
      | none => []
    | _ => []
  | σ => match fieldsOf D σ with
    | some (_, fs) => fs.map (·.2)
    | none => []

/-- The value of the type `σ` that has these parts. -/
def gather (D : Known) (σ : Ty) (vs : List Value) : Option Value :=
  match σ with
  | .list _ => some (.list vs)
  | .variant T args => match vs with
    | .int k :: vs => ((D.variant? T).bind fun d => (d.ctorsAt args)[k.toNat]?).map fun c =>
      .variant T c.1 vs
    | _ => none
  | .fn .. => match vs with
    | .int k :: vs => match D.fns[k.toNat - 1]? with
      | some d => some (.function d.name [] [])
      | none => (D.lams[k.toNat - 1 - D.fns.length]?).map fun L =>
        .closure ((L.caps.map (·.1)).zip vs) L.params L.result L.row L.body
    | _ => none
  | σ => (fieldsOf D σ).map fun q => .record q.1 ((q.2.map (·.1)).zip vs)

mutual

/-- The value of a type that a tree stands for. -/
def decode (D : Known) : Tree → Ty → Option Value
  | .num n, .int k => some (.int (k.wrap n.toInt))
  | .num n, .bool => some (.bool (n != 0))
  | .num _, .unit => some .unit
  | .num _, _ => none
  | .node ts, .str => some (.str (string ts))
  | .node ts, σ => (decodes D ts (partTypes D σ ts)).bind (gather D σ)

def decodes (D : Known) : List Tree → List Ty → Option (List Value)
  | [], [] => some []
  | t :: ts, τ :: τs => do return (← decode D t τ) :: (← decodes D ts τs)
  | _, _ => none

end

mutual

/-- The tree of a number, of a Boolean, of a string or of a list of them, and 0 for another
value. -/
def encode : Value → Tree
  | .int n => .num (.ofInt n)
  | .bool b => .num (if b then 1 else 0)
  | .str s => .node (bytes s)
  | .list vs => .node (encodes vs)
  | _ => .num 0

def encodes : List Value → List Tree
  | [] => []
  | v :: vs => encode v :: encodes vs

end

/-! ## Operations on trees -/

/-- What an operation gives for operands of the types `τs`, or its panic. -/
def applied (D : Known) (o : Op) (τs : List Ty) (ts : List Tree) : Except PanicKind Tree :=
  match (decodes D ts τs).map o.apply with
  | some (.ok v) => .ok (encode v)
  | some (.error (.panic k)) => .error k
  | _ => .ok 0

/-- Whether a value of the type is a number for the machine. -/
def number : Ty → Bool
  | .int _ | .bool => true
  | _ => false

/-- What an operation on numbers gives for operands of the types `τs`, or its panic. -/
def counting (D : Known) (o : Op) (τs : List Ty) (ns : List Int64) : Except PanicKind Int64 :=
  match applied D o τs (ns.map .num) with
  | .ok (.num n) => .ok n
  | .ok (.node _) => .ok 0
  | .error k => .error k

/-- The text of what a program has shown: strings, and numbers as the characters that they are. -/
def text (ts : List Tree) : String :=
  ts.foldl (fun s t => s ++ match t with
    | .num n => String.singleton (.ofNat n.toInt.toNat)
    | .node us => string us) ""

theorem text_append (ts : List Tree) (us : List Tree) :
    text (ts ++ [.node us]) = text ts ++ string us := by
  simp [text, List.foldl_append]

theorem text_newline (ts : List Tree) : text (ts ++ [.num 10]) = text ts ++ "\n" := by
  simp only [text, List.foldl_append]; rfl

end Translate

end Counts

end Stilt
