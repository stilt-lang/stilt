import Stilt.Library.Json.Render
import Stilt.Library.Maps.Functions
import Stilt.Library.Sets
import Stilt.Library.Text

/-!
# Writing and reading by shape

`write` and `read` of `std.json` follow the shape of a type (std.json-writing,
std.json-reading). Each shape is here a function from the JSON of a type's parts to the JSON of
the type, whose `write` and `read` are the shape's branches in the source. So a type built from
these shapes is written and read as the source writes and reads it, and the theorems of
`Stilt.Library.Json.RoundTrip` hold of it. `Json.withToJson` and `Json.withFromJson` give a type
its own impl. `float` takes the text of a float and its reading as two functions, which
`Stilt.Library.Json.Floats` gives for `f32` and `f64`.

Left out are the types that contain themselves, whose JSON is the least fixed point of these
functions.
-/

namespace Stilt.Library.Json

/-- `Missing(path)` and `Mismatch(path, expected, found)`. -/
inductive Failure where
  | missing (path : List Nat)
  | mismatch (path : List Nat) (expected : String) (found : List Nat)
  deriving DecidableEq, Repr

/-- The JSON of a type: `T.name()`, `write` and `read` at a path, what `read_field` gives a
field that no member names, the text of a value when `entries` writes a map with these keys as an
object, and whether `read_entries` reads one from an object. -/
structure Json (T : Type) where
  name : String
  write : List Nat → T → Except Panic Value
  read : List Nat → Value → Except Failure T
  missing : Option T := none
  key : Option (T → List Nat) := none
  keyed : Bool := key.isSome

/-- A type with an impl of `ToJson`, `c` without it: `to_value(x)` is `x.to_json()`, at any path. A
map with such keys is written as an array, whatever their shape. -/
def Json.withToJson {T : Type} (c : Json T) (toJson : T → Except Panic Value) : Json T :=
  { c with write := fun _ x => toJson x, key := none, keyed := c.keyed }

/-- A type with an impl of `FromJson`, `c` without it: `from_value(v)` is `T.from_json(v)`, whose
error is raised as it is. A field of the type is missing where no member names it, even when its
shape is `Option`, and a map with such keys is read from an array. -/
def Json.withFromJson {T : Type} (c : Json T) (fromJson : Value → Except Failure T) : Json T :=
  { c with read := fun _ v => fromJson v, missing := none, keyed := false }

/-- `"{path}[{i}]"`. -/
def atIndex (path : List Nat) (i : Nat) : List Nat :=
  path ++ 91 :: ((Text.digits i).map Char.toNat ++ [93])

/-- `"{path}.{name}"`. -/
def atMember (path name : List Nat) : List Nat := path ++ 46 :: name

/-- The first `n` characters of a text, on its UTF-8. A byte from 0x80 to 0xbf goes on with a
character. -/
def firstChars : Nat → List Nat → List Nat
  | _, [] => []
  | n, b :: r =>
    if 0x80 ≤ b ∧ b < 0xc0 then b :: firstChars n r
    else match n with
      | 0 => []
      | n + 1 => b :: firstChars n r

/-- `raise wrong()`: `mismatch(T.name(), v, path)`. -/
def wrong {T : Type} (name : String) (path : List Nat) (v : Value) : Except Failure T :=
  .error (.mismatch path name (firstChars 40 (render v)))

/-! ## Shapes without parts -/

/-- The decimal text of an integer. -/
def intText (n : Int) : List Nat :=
  if n < 0 then 45 :: (Text.digits n.natAbs).map Char.toNat else (Text.digits n.natAbs).map Char.toNat

/-- The number that digits write in decimal. -/
def digitsRead (ds : List Nat) : Int := (Text.read (ds.map Char.ofNat) : Nat)

/-- The integer that a text writes in decimal, when it writes one. -/
def intRead : List Nat → Int
  | 45 :: ds => -digitsRead ds
  | ds => digitsRead ds

/-- `n.parse(text)`: the integer of the type whose text it is (meta.shape-accessors). -/
def parseInt (k : IntTy) (text : List Nat) : Option Int :=
  if k.Contains (intRead text) ∧ intText (intRead text) = text then some (intRead text) else none

/-- The text that `read` gives `n.parse`: `-0` is 0. -/
def unsigned (text : List Nat) : List Nat := if text = [45, 48] then [48] else text

def int (k : IntTy) (name : String) : Json Int where
  name := name
  write _ n := .ok (.number (intText n))
  read path v := match v with
    | .number text => match parseInt k (unsigned text) with
      | some n => .ok n
      | none => wrong name path v
    | _ => wrong name path v

/-- A float type. `text` gives the text of a finite value as it prints, and that of a NaN or an
infinity as `.error`. `parse` is `read_float`: the number that a text writes, rounded once to the
type. -/
def float {F : Type} (name : String) (text : F → Except String (List Nat))
    (parse : List Nat → Option F) : Json F where
  name := name
  write path x := match text x with
    | .ok t => .ok (.number t)
    | .error t => .error (.explicit
        ("the float at " ++ String.ofList (path.map Char.ofNat) ++ " is " ++ t ++
          ", which JSON has no number for"))
  read path v := match v with
    | .number t => match parse t with
      | some x => .ok x
      | none => wrong name path v
    | _ => wrong name path v

def bool : Json Bool where
  name := "bool"
  write _ b := .ok (.bool b)
  read path v := match v with
    | .bool b => .ok b
    | _ => wrong "bool" path v

def str : Json (List Nat) where
  name := "str"
  write _ s := .ok (.text s)
  read path v := match v with
    | .text s => .ok s
    | _ => wrong "str" path v
  key := some id

def unit' : Json Unit where
  name := "()"
  write _ _ := .ok .null
  read path v := match v with
    | .null => .ok ()
    | _ => wrong "()" path v

/-! ## Shapes with parts -/

section
variable {T K V : Type}

def option (c : Json T) (name : String) : Json (Option T) where
  name := name
  write path x := match x with
    | some x => c.write path x
    | none => .ok .null
  read path v := match v with
    | .null => .ok none
    | v => (c.read path v).map some
  missing := some none

/-- `elements(xs, path)`, from the element `i` on. -/
def elements (c : Json T) (path : List Nat) : Nat → List T → Except Panic (List Value)
  | _, [] => .ok []
  | i, x :: xs => do
    let v ← c.write (atIndex path i) x
    return v :: (← elements c path (i + 1) xs)

/-- `read_all(items, path)`, from the element `i` on. -/
def readAll (c : Json T) (path : List Nat) : Nat → List Value → Except Failure (List T)
  | _, [] => .ok []
  | i, v :: vs => do
    let x ← c.read (atIndex path i) v
    return x :: (← readAll c path (i + 1) vs)

def list (c : Json T) (name : String) : Json (List T) where
  name := name
  write path xs := (elements c path 0 xs).map .array
  read path v := match v with
    | .array items => readAll c path 0 items
    | _ => wrong name path v

/-- `[T; n]`, as a list. -/
def array' (c : Json T) (n : Nat) (name : String) : Json (List T) where
  name := name
  write path xs := (elements c path 0 xs).map .array
  read path v := match v with
    | .array items => if items.length = n then readAll c path 0 items else wrong name path v
    | _ => wrong name path v

/-- `Set<T>`. -/
def set [BEq T] (c : Json T) (name : String) : Json (Set' T) where
  name := name
  write path s := (elements c path 0 (Sets.toList s)).map .array
  read path v := match v with
    | .array items => (readAll c path 0 items).map Sets.fromList
    | _ => wrong name path v

/-- The tuple `(K, V)`. -/
def pair (k : Json K) (v : Json V) (name : String) : Json (K × V) where
  name := name
  write path p := do
    let a ← k.write (atIndex path 0) p.1
    let b ← v.write (atIndex path 1) p.2
    return .array [a, b]
  read path x := match x with
    | .array [a, b] => do
      let a ← k.read (atIndex path 0) a
      let b ← v.read (atIndex path 1) b
      return (a, b)
    | _ => wrong name path x

/-- The members that `entries` writes for a map whose key type's shape is `Str`. -/
def members (key : K → List Nat) (v : Json V) (path : List Nat) :
    List (K × V) → Except Panic (List (List Nat × Value))
  | [] => .ok []
  | (k, x) :: es => do
    let y ← v.write (atMember path (key k)) x
    return (key k, y) :: (← members key v path es)

/-- The loop of `read_entries` over the members of an object. -/
def readMembers (k : Json K) (v : Json V) (path : List Nat) :
    List (List Nat × Value) → Except Failure (List (K × V))
  | [] => .ok []
  | (name, x) :: ms => do
    let a ← k.read path (.text name)
    let b ← v.read (atMember path name) x
    return (a, b) :: (← readMembers k v path ms)

def map [BEq K] (k : Json K) (v : Json V) (pairName name : String) : Json (Map K V) where
  name := name
  write path m := match k.key with
    | some key => (members key v path (Maps.entries m)).map .object
    | none => (elements (pair k v pairName) path 0 (Maps.entries m)).map .array
  read path x := match k.keyed, x with
    | true, .object ms => (readMembers k v path ms).map Maps.fromEntries
    | false, .array items => (readAll (pair k v pairName) path 0 items).map Maps.fromEntries
    | _, _ => wrong name path x

end

/-! ## Fields -/

/-- The fields of a tuple or a record, in their order, whose values are those of the nested
pairs `A × (B × … Unit)`. -/
inductive Fields : Type → Type 1
  | nil : Fields Unit
  | cons {A B : Type} (name : List Nat) (c : Json A) (rest : Fields B) : Fields (A × B)

namespace Fields

def names : {T : Type} → Fields T → List (List Nat)
  | _, .nil => []
  | _, .cons name _ rest => name :: rest.names

/-- The elements that a tuple writes, from the field `i` on. -/
def writeTuple : {T : Type} → Fields T → List Nat → Nat → T → Except Panic (List Value)
  | _, .nil, _, _, _ => .ok []
  | _, .cons _ c rest, path, i, (a, b) => do
    let v ← c.write (atIndex path i) a
    return v :: (← rest.writeTuple path (i + 1) b)

/-- `fields.build(|f| try read(items.get(f.index()) else Null, …))`. -/
def readTuple : {T : Type} → Fields T → List Nat → Nat → List Value → Except Failure T
  | _, .nil, _, _, _ => .ok ()
  | _, .cons _ c rest, path, i, items => do
    let a ← c.read (atIndex path i) ((items[i]?).getD .null)
    return (a, ← rest.readTuple path (i + 1) items)

/-- The members that a record writes. -/
def writeRecord : {T : Type} → Fields T → List Nat → T → Except Panic (List (List Nat × Value))
  | _, .nil, _, _ => .ok []
  | _, .cons name c rest, path, (a, b) => do
    let v ← c.write (atMember path name) a
    return (name, v) :: (← rest.writeRecord path b)

/-- The loop of `read_field`, which keeps the last member of a name. -/
def found (name : List Nat) (ms : List (List Nat × Value)) : Option Value :=
  ms.foldl (fun found m => if m.1 = name then some m.2 else found) none

/-- `read_field(members, name, path)`. -/
def readField {A : Type} (c : Json A) (ms : List (List Nat × Value)) (name path : List Nat) :
    Except Failure A :=
  match found name ms with
  | some v => c.read (atMember path name) v
  | none => match c.missing with
    | some a => .ok a
    | none => .error (.missing (atMember path name))

def readRecord : {T : Type} → Fields T → List Nat → List (List Nat × Value) → Except Failure T
  | _, .nil, _, _ => .ok ()
  | _, .cons name c rest, path, ms => do
    let a ← readField c ms name path
    return (a, ← rest.readRecord path ms)

end Fields

def tuple {T : Type} (fs : Fields T) (name : String) : Json T where
  name := name
  write path x := (fs.writeTuple path 0 x).map .array
  read path v := match v with
    | .array items => if items.length = fs.names.length then fs.readTuple path 0 items
      else wrong name path v
    | _ => wrong name path v

def record {T : Type} (fs : Fields T) (name : String) : Json T where
  name := name
  write path x := (fs.writeRecord path x).map .object
  read path v := match v with
    | .object ms => fs.readRecord path ms
    | _ => wrong name path v

/-! ## Variants -/

/-- A variant of a type: its name, the JSON of its payload, `()` when it has none, and the
functions between the two. -/
structure Case (T : Type) : Type 1 where
  Payload : Type
  name : List Nat
  payload : Json Payload
  make : Payload → T
  get : T → Option Payload

/-- The loop that `write` runs over the variants, from what it has so far. -/
def writeCases {T : Type} (path : List Nat) (x : T) :
    List (Case T) → Value → Except Panic Value
  | [], out => .ok out
  | c :: cs, out => match c.get x with
    | none => writeCases path x cs out
    | some p => do
      let v ← c.payload.write (atMember path c.name) p
      writeCases path x cs (match v with
        | .null => .text c.name
        | items => .object [(c.name, items)])

/-- `bare` in `read_variant`: whether `null` reads as the payload of the variant. -/
def Case.bare {T : Type} (c : Case T) (path : List Nat) : Bool :=
  (c.payload.read path .null).toBool

/-- `read_variant(cases, v, path)`. -/
def readCases {T : Type} (path : List Nat) (v : Value) : List (Case T) → Except Failure (Option T)
  | [] => .ok none
  | c :: cs => match v with
    | .text name =>
      if c.bare path && name == c.name then (c.payload.read path .null).map fun p => some (c.make p)
      else readCases path v cs
    | .object [(name, payload)] =>
      if !c.bare path && name == c.name then
        (c.payload.read (atMember path name) payload).map fun p => some (c.make p)
      else readCases path v cs
    | _ => readCases path v cs

def variants {T : Type} (cs : List (Case T)) (name : String) : Json T where
  name := name
  write path x := writeCases path x cs .null
  read path v := match readCases path v cs with
    | .ok (some x) => .ok x
    | .ok none => wrong name path v
    | .error e => .error e

end Stilt.Library.Json
