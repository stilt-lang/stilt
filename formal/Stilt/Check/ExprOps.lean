import Stilt.Check.ExprTraits

/-!
# The signatures of operations

An operation of the calculus writes few of its types: `xs.push(x)` is an operation of any list, and
an empty map has the type that its place expects. The checker of bodies types the operands first,
each with a hint, the type that the operation and the operands before it make likely
(`operandHint`). From their types and the type expected of the value it then finds the signature
(`signature?`), and checks what `HasType.op` asks of it (`opType?`). The hints and the expected type
are guesses: each signature comes with its derivation, and the operands are checked against it.
-/

namespace Stilt.Check

/-! ## Hints -/

/-- The element type of a list, of a set or of a view. -/
def elemOf : Option Ty → Option Ty
  | some (.list τ) | some (.set τ) | some (.view τ) => some τ
  | _ => none

/-- The key type of a map. -/
def keyOf : Option Ty → Option Ty
  | some (.map κ _) => some κ
  | _ => none

/-- The value type of a map. -/
def valueOf : Option Ty → Option Ty
  | some (.map _ υ) => some υ
  | _ => none

/-- The types of the operands of an operation that writes them. -/
def writtenOperands : Op → List Ty
  | .not | .showBool => [.bool]
  | .bcompare _ => [.bool, .bool]
  | .neg k | .complement k | .convert k _ | .wrapTo k _ | .toFloat k _ | .showInt k | .inBase k .. =>
    [.int k]
  | .arith _ k | .wrapping _ k | .bitwise _ k | .compare _ k => [.int k, .int k]
  | .shift _ k k' => [.int k, .int k']
  | .intMethod m k => .int k :: ((m.second k).map Ty.int).toList
  | .floatTo f _ | .fneg f | .fixed f _ | .scientific f _ => [.float f]
  | .farith _ f | .fcompare _ f | .fmethod _ f => [.float f, .float f]
  | .slice => [.str, .i64, .i64]
  | .padStr _ => [.str, .i64, .str]
  | .world (.sharedNew u) => [u]
  | _ => []

/-- The likely type of the operand after those of the types `prev`, of an operation whose value has
the type `want`, if it is known. -/
def operandHint (o : Op) (want : Option Ty) (prev : List Ty) : Option Ty :=
  let i := prev.length
  let first := prev.head?
  match o with
  | .tuple => match want with
    | some (.tuple τs) => τs[i]?
    | _ => none
  | .structural .. | .sameCell => first
  | .sortedByKey .. => if i = 1 then want else none
  | .view => if i = 0 then elemOf want else some .i64
  | .list .push => if i = 0 then want else elemOf first
  | .list (.range _) => if i = 0 then elemOf want else first
  | .list .slice | .list .removeAt => if i = 0 then want else some .i64
  | .list .insert => if i = 0 then want else if i = 1 then some .i64 else elemOf first
  | .list (.checked ..) => if i = 0 then elemOf want else first
  | .map .withDefault => valueOf want
  | .map .insert => if i = 0 then want else if i = 1 then keyOf first else valueOf first
  | .map .equal => first
  | .map _ => if i = 1 then keyOf first else if i = 2 then valueOf first else none
  | .list .fromCodePoint => some (.int .u32)
  | .set .fromList => (elemOf want).map .list
  | .set .contains => if i = 1 then elemOf first else none
  | .set .insert | .set .remove => if i = 0 then want else elemOf first
  | .set _ => first
  | o => (writtenOperands o)[i]?

/-! ## Signatures -/

/-- The integer types. -/
def intTys : List IntTy := [.i64, .i32, .i16, .i8, .u64, .u32, .u16, .u8]

/-- The integer type of the bounds `lo` and `hi`. -/
def boundsTy (lo hi : Int) : Option { k : IntTy // k.min = lo ∧ k.max = hi } :=
  intTys.findSome? fun k => if h : k.min = lo ∧ k.max = hi then some ⟨k, h⟩ else none

/-- A signature of an operation: the types of its operands and of its value, with its derivation. -/
abbrev Signature (o : Op) := { s : List Ty × Ty // o.Sig s.1 s.2 }

/-- A signature, from its derivation. -/
def sig {o : Op} {τs : List Ty} {τ : Ty} (h : o.Sig τs τ) : Except Reason (Signature o) :=
  .ok ⟨(τs, τ), h⟩

/-- A signature under a condition. -/
def sigIf {o : Op} {τs : List Ty} {τ : Ty} (P : Prop) [Decidable P] (h : P → o.Sig τs τ) (why : Reason) :
    Except Reason (Signature o) :=
  if hp : P then sig (h hp) else .error why

/-- The type to take for a part that an operand or the expected type gives, `Never` when neither
does. -/
def orNever (τ : Option Ty) : Ty := τ.getD .never

/-- The signature of a function of lists on operands of the types `σs`, whose value `want` is
expected of. -/
def listSig (l : ListOp) (want : Option Ty) (σs : List Ty) : Except Reason (Signature (.list l)) :=
  let first := σs.head?
  let elem := orNever (elemOf first <|> elemOf want)
  match l with
  | .len => sig (.list (.len (τ := elem)))
  | .isEmpty => sig (.list (.isEmpty (τ := elem)))
  | .push => sig (.list (.push (τ := orNever (elemOf first <|> elemOf want <|> σs[1]?))))
  | .range _ => match σs with
    | [.int k, _] | [_, .int k] => sig (.list (.range (k := k)))
    | _ => .error "a range of something else than integers"
  | .join => sig (.list .join)
  | .slice => sig (.list (.slice (τ := elem)))
  | .insert => sig (.list (.insert (τ := orNever (elemOf first <|> elemOf want <|> σs[2]?))))
  | .removeAt => sig (.list (.removeAt (τ := elem)))
  | .chars => sig (.list .chars)
  | .bytes => sig (.list .bytes)
  | .codePoints => sig (.list .codePoints)
  | .nextLine => sig (.list .nextLine)
  | .find _ => sig (.list .find)
  | .fromUtf8 false => sig (.list .fromUtf8)
  | .fromUtf8 true => sig (.list .fromUtf8Lossy)
  | .fromCodePoint => sig (.list .fromCodePoint)
  | .checked o lo hi => match boundsTy lo hi with
    | some ⟨k, hl, hh⟩ =>
      sig (τs := [.int k, .int k]) (τ := .list (.int k)) (.list (by subst hl hh; exact .checked))
    | none => .error "a checked operation at bounds of no integer type"
  | .narrow lo hi => match boundsTy lo hi, first with
    | some ⟨k', hl, hh⟩, some (.int k) =>
      sig (τs := [.int k]) (τ := .list (.int k')) (.list (by subst hl hh; exact .narrow))
    | _, _ => .error "a conversion of something else than an integer, or to no integer type"
  | .truncate lo hi => match boundsTy lo hi, first with
    | some ⟨k, hl, hh⟩, some (.float f) =>
      sig (τs := [.float f]) (τ := .list (.int k)) (.list (by subst hl hh; exact .truncate))
    | _, _ => .error "a conversion of something else than a float, or to no integer type"
  | .split => sig (.list .split)
  | .lines => sig (.list .lines)
  | .splitWhitespace => sig (.list .splitWhitespace)

/-- The signature of a function of maps, of the keys `κ` and the values `υ`. -/
def mapSigAt {κ : Ty} (υ : Ty) (hκ : κ.Key) : (m : MapOp) → Except Reason (Signature (.map m))
  | .new => sig (.map (.new (τ := υ) hκ))
  | .withDefault => sig (.map (.withDefault (τ := υ) hκ))
  | .len => sig (.map (.len (τ := υ) hκ))
  | .isEmpty => sig (.map (.isEmpty (τ := υ) hκ))
  | .contains => sig (.map (.contains (τ := υ) hκ))
  | .index => sig (.map (.index (τ := υ) hκ))
  | .getOr => sig (.map (.getOr (τ := υ) hκ))
  | .insert => sig (.map (.insert (τ := υ) hκ))
  | .remove => sig (.map (.remove (τ := υ) hκ))
  | .keys => sig (.map (.keys (τ := υ) hκ))
  | .values => sig (.map (.values (τ := υ) hκ))
  | .entries => sig (.map (.entries (τ := υ) hκ))
  | .equal => do let ⟨hυ⟩ ← tyKey υ; sig (.map (.equal hκ hυ))

/-- The signature of a function of maps, whose types the expected type gives when it makes the map,
and the map otherwise. -/
def mapSig (m : MapOp) (want : Option Ty) (σs : List Ty) : Except Reason (Signature (.map m)) := do
  let τ := match m with
    | .new | .withDefault => want
    | _ => σs.head?
  let some κ := keyOf τ | throw "a function of maps whose key type is unknown"
  let ⟨hκ⟩ ← tyKey κ
  mapSigAt (orNever (valueOf τ)) hκ m

/-- The signature of a function of sets, of the elements `κ`. -/
def setSigAt {κ : Ty} (hκ : κ.Key) : (m : SetOp) → Except Reason (Signature (.set m))
  | .new => sig (.set (.new hκ))
  | .fromList => sig (.set (.fromList hκ))
  | .len => sig (.set (.len hκ))
  | .isEmpty => sig (.set (.isEmpty hκ))
  | .contains => sig (.set (.contains hκ))
  | .insert => sig (.set (.insert hκ))
  | .remove => sig (.set (.remove hκ))
  | .toList => sig (.set (.toList hκ))
  | .combine _ => sig (.set (.combine hκ))
  | .relate _ => sig (.set (.relate hκ))

/-- The signature of a function of sets, whose element type the expected type gives when it makes
the set, and its operand otherwise. -/
def setSig (m : SetOp) (want : Option Ty) (σs : List Ty) : Except Reason (Signature (.set m)) := do
  let τ := match m with
    | .new => elemOf want
    | .fromList => elemOf want <|> elemOf σs.head?
    | _ => elemOf σs.head?
  let some κ := τ | throw "a function of sets whose element type is unknown"
  let ⟨hκ⟩ ← tyKey κ
  setSigAt hκ m

/-- The signature of an operation on the world. -/
def worldSig : (k : WorldOp) → Except Reason (Signature (.world k))
  | .write .. => sig (.world .write)
  | .readLine => sig (.world .readLine)
  | .readAll => sig (.world .readAll)
  | .native _ => sig (.world .native)
  | .sharedNew u => sigIf u.Closed (fun h => .world (.sharedNew h)) "a cell of a type with a row variable"

/-- The signature of a view: of the whole, of a part, or of a part of a view. -/
def viewSig (σs : List Ty) : Except Reason (Signature .view) :=
  let viewed (τ : Ty) := s!"`{tyText τ}` can't be viewed"
  match σs with
  | [τ] => sigIf (τ.viewable = true) .viewAll (viewed τ)
  | .view τ :: _ => sigIf (τ.viewable = true) .viewPart (viewed τ)
  | τ :: _ => sigIf (τ.viewable = true) .viewOf (viewed τ)
  | [] => .error "a view of nothing"

/-- The signature of an operation that reads or writes text, whose types it writes. -/
def textSig : (o : Op) → Except Reason (Signature o)
  | .str _ => sig .str
  | .showInt _ => sig .showInt
  | .showBool => sig .showBool
  | .pad .. => sig .pad
  | .inBase .. => sig .inBase
  | .parses _ => sig .parses
  | .parsed _ => sig .parsed
  | .fparses _ => sig .fparses
  | .fparsed _ => sig .fparsed
  | .fixed .. => sig .fixed
  | .scientific .. => sig .scientific
  | .len => sig .len
  | .isEmpty => sig .isEmpty
  | .slice => sig .slice
  | .strMap _ => sig .strMap
  | .replace _ => sig .replace
  | .charCount => sig .charCount
  | .count => sig .count
  | .search _ => sig .search
  | .scompare _ => sig .scompare
  | .strClass _ => sig .strClass
  | .padStr _ => sig .padStr
  | _ => .error "an operation without a signature"

/-- The signature of a panic, with the operands of its kind (`PanicKind.Operands`): it has the type
that its place expects. -/
def panicSig (want : Option Ty) (σs : List Ty) : (k : PanicKind) → Except Reason (Signature (.panic k))
  | .checkError => .error "code with an error"
  | .explicit | .unwrap => sig (.panic (τs := [.str]) (τ := orNever want) rfl)
  | .unreachable | .assert | .hole => sig (.panic (τs := []) (τ := orNever want) rfl)
  | .bounds => sigIf (τs := σs) (τ := orNever want) (σs.length = 1) (fun h => .panic h)
    "a panic of `bounds` without its operand"
  | .overflow | .divideByZero | .utf8Boundary | .missingKey | .deadlock =>
    sig (.panic (τs := σs) (τ := orNever want) trivial)

/-- The signature of an operation whose operands have the types `σs` and whose value `want` is
expected of. -/
def signature? (o : Op) (want : Option Ty) (σs : List Ty) : Except Reason (Signature o) :=
  match o with
  | .tuple =>
    -- The expected type when the elements fit it, so that a function's row grows in its element.
    let τs := match want with
      | some (.tuple τs) => if FitsAll σs τs then τs else σs
      | _ => σs
    sigIf (τs ≠ []) .tuple "a tuple without elements"
  | .not => sig .not
  | .float k m s e => sigIf ((FloatVal.ofScientific k m s e).isInf = false) .float
      "a float literal that its type can't hold"
  | .neg k => sigIf (k.signed = true) .neg "a unary `-` on an unsigned type"
  | .arith .. => sig .arith
  | .wrapping .. => sig .wrapping
  | .shift .. => sig .shift
  | .bitwise .. => sig .bitwise
  | .complement _ => sig .complement
  | .compare .. => sig .compare
  | .convert k k' => sigIf (k'.min ≤ k.min ∧ k.max ≤ k'.max) (fun h => .convert h.1 h.2)
      "a conversion to a type that doesn't hold every value"
  | .wrapTo .. => sig .wrapTo
  | .toFloat .. => sig .toFloat
  | .floatTo .. => sig .floatTo
  | .fneg _ => sig .fneg
  | .farith o _ => sigIf (o ≠ .rem) .farith "a remainder of floats"
  | .fcompare .. => sig .fcompare
  | .fmethod m k =>
    if hn : m = .isNan then sig (τs := [.float k]) (τ := .bool) (by subst hn; exact .fisNan)
    else if hb : m.binary = true then sig (.fbinary hb)
    else sig (.funary (by simpa using hb) hn)
  | .bcompare _ => sig .bcompare
  | .concat => sig (.concat (n := σs.length))
  | .intMethod .. => sig .intMethod
  | .showValue => sig (.showValue (τ := orNever σs.head?))
  | .structural .. => sig (.structural (τ := orNever (σs.find? (· ≠ .never))))
  | .sameCell => match σs with
    | .shared τ :: _ => sig (.sameCell (τ := τ))
    | _ => .error "a comparison of something else than handles"
  | .sortedByKey .. => sig (.sortedByKey (κ := orNever (elemOf σs.head?)) (τ := orNever (elemOf σs[1]?)))
  | .panic k => panicSig want σs k
  | .list l => listSig l want σs
  | .map m => mapSig m want σs
  | .set m => setSig m want σs
  | .view => viewSig σs
  | .copy => sig (.copy (τ := orNever (elemOf σs.head?)))
  | .world k => worldSig k
  | .valueOf _ υ => sigIf (υ.isValueType = true) .valueOf "a value parameter of no value type"
  | o => textSig o

/-! ## Operations -/

/-- What `HasType.op` asks of an operation in the row `ρ` beside its operands, of the types `σs`,
where it gives a value of type `τ`. -/
def OpTyped (D : Decls) (scope : RowScope) (ρ : Row) (o : Op) (σs : List Ty) (τ : Ty) : Prop :=
  ∃ τs, o.Sig τs τ ∧ FitsAll σs τs ∧ o.KeysIn D τs τ ∧ o.BoundsIn D scope τs ∧
    (o.io = true → ρ.io = true)

/-- The type of an operation's value, from its operands' types. -/
def opType? (D : Decls) (scope : RowScope) (ρ : Row) (o : Op) (want : Option Ty) (σs : List Ty) :
    Except Reason { τ : Ty // OpTyped D scope ρ o σs τ } := do
  let ⟨(τs, τ), hs⟩ ← signature? o want σs
  if hf : FitsAll σs τs then
    let ⟨hk⟩ ← Checked.all (P := D.Key) (key? D) (o.keyTypes τs τ)
    let ⟨hb⟩ ← Checked.all (P := fun p : PreludeTrait × Ty => D.Implements scope p.1 p.2)
      (fun p => implements? D scope p.1 p.2) (o.traitsNeeded τs)
    if hv : ∀ p ∈ o.valueArg?, p.1.valueOf scope.types p.2 = true then
      if hio : o.io = true → ρ.io = true then return ⟨τ, τs, hs, hf, hk, ⟨hb, hv⟩, hio⟩
      else throw "reads or writes the world where the row lacks `io`"
    else throw "reads no value parameter in scope"
  else throw s!"operands of the types `({tysText σs})` where `({tysText τs})` are expected"

end Stilt.Check
