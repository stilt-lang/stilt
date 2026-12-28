import Stilt.Inference.Unify
import Stilt.Typing

/-!
# Bodies as they are written

The expressions that inference reads, without the types that a program leaves out, and the state
that inference carries through a body (types.inferred-per-body).

A term gives the source position of each expression that may introduce an unknown, which places
the error of a type that stays undecided (types.undecided-type-location).

The terms are those whose types the paragraphs on inference speak of. Two things are done before
inference here: a closure, and a call of a function of unknown type, carry their rows
(effects.inference), and the bare names of a pattern are read (patterns.variants-by-type). No term
calls a trait's method, and a function used is one without row variables.
-/

namespace Stilt.Inference

/-- A literal whose type its context decides: `n`, or the float literal `m·10^e`, or `m·10^-e`
when `neg` holds (numbers.integer-literals and numbers.float-literals). -/
inductive Lit where
  | int (n : Int)
  | float (m : Nat) (neg : Bool) (e : Nat)
  deriving DecidableEq

/-- The types a literal can take. -/
def Lit.kind : Lit → Kind
  | .int _ => .int
  | .float .. => .float

/-- A literal as the calculus has it at a type, once inference has decided it. -/
def Lit.expr : Lit → Ty → Expr
  | .int n, .float f => .form .intFloat (.op (.float f n.toNat false 0) [])
  | .int n, _ => .int n
  | .float m s e, .float f => .op (.float f m s e) []
  | .float .., _ => .unit

/-- That a literal fits its type; one that doesn't is E0320 (numbers.integer-literals and
numbers.float-literals). The calculus writes a negative literal at a float type as a negation,
which this model leaves out. -/
def Lit.Fits : Lit → Ty → Prop
  | .int n, .int k => k.Contains n
  | .int n, .float f => 0 ≤ n ∧ f.Represents n.toNat ∧
      (FloatVal.ofScientific f n.toNat false 0).isInf = false
  | .float m s e, .float f => (FloatVal.ofScientific f m s e).isInf = false
  | _, _ => False

/-- A value whose type is its own. -/
inductive Const where
  | bool (b : Bool) | str (s : String) | unit

def Const.type : Const → Ty
  | .bool _ => .bool
  | .str _ => .str
  | .unit => .unit

def Const.expr : Const → Expr
  | .bool b => .bool b
  | .str s => .op (.str s) []
  | .unit => .unit

/-- An operator whose two operands have one type (numbers.no-implicit-conversions and
numbers.comparisons). -/
inductive BinOp where
  | arith (o : Arith)
  | compare (c : Cmp)

/-- The operation of the calculus that an operator is at a type of its operands, if it is defined
there; one that isn't is E0317. The model leaves out comparisons of structures, which their traits
decide. -/
def BinOp.at? : BinOp → Ty → Option Op
  | .arith o, .int k => some (.arith o k)
  | .arith o, .float f => if o = .rem then none else some (.farith o f)
  | .compare c, .int k => some (.compare c k)
  | .compare c, .float f => some (.fcompare c f)
  | .compare c, .bool => some (.bcompare c)
  | .compare c, .str => some (.scompare c)
  | _, _ => none

def BinOp.result : BinOp → Ty → Ty
  | .arith _, τ => τ
  | .compare _, _ => .bool

/-- Whether an arithmetic operator isn't defined on its left operand, of a type that is known, which
is E0317 before the right operand is checked against that type (expressions.left-operand-first). A
type parameter, `Never` and a comparison are left to what the operation asks once every type is
decided. -/
def BinOp.undefinedAt : BinOp → Ty → Bool
  | .compare _, _ | .arith _, .int _ | .arith _, .float _ | .arith _, .param _ | .arith _, .never => false
  | .arith _, _ => true

mutual

/-- An expression as a program writes it. -/
inductive Term where
  | var (x : Name)
  | lit (at' : Nat) (l : Lit)
  | const (c : Const)
  /-- `[e, …]`; a `[]` introduces its element type. -/
  | list (at' : Nat) (es : Terms)
  | tuple (es : Terms)
  /-- A use of a declared function, instantiated afresh (types.no-type-arguments). -/
  | use (at' : Nat) (f : Name)
  /-- `C(e, …)`, a variant of the variant type `T`, instantiated afresh. -/
  | variant (at' : Nat) (T C : Name) (es : Terms)
  /-- `R { f: e, … }`, the fields `fs` given the expressions `es`, as they are written, of the
  record type `R`, instantiated afresh. -/
  | record (at' : Nat) (R : Name) (fs : List Name) (es : Terms)
  /-- `|x, y: T| body`, each parameter with its annotation, if it has one; `atBody` is where its
  body starts, which introduces the closure's result type where the body has type `Never`
  (types.undecided-type-location). -/
  | closure (at' atBody : Nat) (ps : List (Name × Option Ty)) (row : Row) (body : Term)
  /-- A key path, which means `|x| xK`: `body` is `xK`, for a name `x` that the program doesn't
  write (expressions.key-paths and `Term.key`). -/
  | keyPath (at' atBody : Nat) (row : Row) (x : Name) (body : Term)
  /-- `f(e, …)`; `row` is the row of `f`, which inference of effects gives. -/
  | call (row : Row) (f : Term) (es : Terms)
  /-- `let x: T = e`, or `var`, and the rest of its block. -/
  | bind (mutable : Bool) (x : Name) (ann : Option Ty) (e rest : Term)
  | seq (a rest : Term)
  | ite (c a b : Term)
  /-- `match e { p => b, … }`. -/
  | «match» (at' : Nat) (e : Term) (arms : Arms)
  | binary (o : BinOp) (a b : Term)
  /-- `e.f`, a field of a record or, as `e.0`, of a tuple, or one read through an `Option`. -/
  | field (e : Term) (f : Name)
  | index (e i : Term)
  /-- `e.len()` on a list. -/
  | len (e : Term)
  /-- `x.push(e)` on a list that `x` holds. -/
  | push (x : Name) (e : Term)
  /-- `for x in e { body }`. -/
  | forIn (x : Name) (e body : Term)
  /-- `for x in a..b { body }`, or `a..=b`. -/
  | range (x : Name) (inclusive : Bool) (a b body : Term)
  /-- `p = e`. -/
  | assign (p e : Term)
  /-- `unreachable()`, of type `Never`. -/
  | stop
  /-- `?`, a hole, of the type that its context expects (declarations.typed-holes). -/
  | hole (at' : Nat)

/-- Expressions in a row, as arguments and elements are written. -/
inductive Terms where
  | nil
  | cons (e : Term) (es : Terms)

/-- The arms of a `match`. -/
inductive Arms where
  | nil
  /-- `p => b`. -/
  | cons (p : Pattern) (b : Term) (arms : Arms)
  /-- `p if g => b`. -/
  | guarded (p : Pattern) (g b : Term) (arms : Arms)

end

/-- How many expressions there are. -/
def Terms.length : Terms → Nat
  | .nil => 0
  | .cons _ es => es.length + 1

/-- A step of a key path's chain: `.f`, `[i]` or the call `.len()`. -/
inductive Step where
  | field (f : Name)
  | index (i : Term)
  | len

/-- `eK`, the chain `K` followed from the expression `e`. -/
def Term.along (e : Term) : List Step → Term
  | [] => e
  | .field f :: K => (Term.field e f).along K
  | .index i :: K => (Term.index e i).along K
  | .len :: K => (Term.len e).along K

/-- The key path `K`, which means `|x| xK` (expressions.key-paths). -/
abbrev Term.key (at' atBody : Nat) (row : Row) (x : Name) (K : List Step) : Term :=
  .keyPath at' atBody row x ((Term.var x).along K)

/-! ## What inference reads and carries -/

/-- What a body sees of a function: its signature (types.inferred-per-body). -/
structure FnSig where
  typeParams : List TypeParam
  rowParams : List Name
  type : Ty

/-- What a body sees of the items of a program: signatures and type declarations, and no body. -/
structure Sigs where
  fn : Name → Option FnSig
  record : Name → Option RecordDecl
  variant : Name → Option VariantDecl

/-- The signatures of a program's declarations. -/
def sigs (D : Decls) : Sigs where
  fn f := (D.fn? f).map fun d => ⟨d.typeParams, d.rowParams, d.type⟩
  record := D.record?
  variant := D.variant?

/-- Why inference stops. -/
inductive Reason where
  /-- E0311 at an expression whose type isn't its expected type (types.mismatch). -/
  | mismatch (at' : Term) (expected found : Ty)
  /-- E0312 at an expression whose type must be known (types.known-types). -/
  | unknown (at' : Term)
  /-- A literal took its default type at an expression whose type must be known; inference stops
  there only when it is asked to (`infer`). -/
  | defaulted (at' : Term)
  /-- E0324 at a key path where no function type is expected (expressions.key-paths). -/
  | noFunction (at' : Term)
  /-- E0401 at an expression that is no place, where one is needed (modes.places). -/
  | notPlace (at' : Term)
  /-- Another error at an expression: a name that isn't declared, a field that the type doesn't
  have, a count that is wrong, or an operation that the type doesn't have. -/
  | wrong (at' : Term)

/-- What inference carries through a body: what it knows of the unknowns, the position of the
expression that introduced each, the newest first, and what the body must still meet once every
type is decided. -/
structure St where
  store : Store
  origins : List (Name × Nat)
  later : Decls → TySubst → Prop

/-- What inference starts a body with. -/
def St.start : St := ⟨⟨[], []⟩, [], fun _ _ => True⟩

/-- An instantiation that decides every type of the body, and meets what the body must meet. -/
structure St.Holds (S : St) (D : Decls) (ρ : TySubst) : Prop where
  sat : S.store.Sat ρ
  later : S.later D ρ

/-- A step of inference. -/
def M (α : Type) := St → Except Reason (α × St)

instance : Monad M where
  pure a S := .ok (a, S)
  bind m f S := match m S with
    | .ok (a, S') => f a S'
    | .error r => .error r

/-- The `n`-th unknown's name, which no program writes. -/
def unknown (n : Nat) : Name := "?" ++ n.repr

def fail {α : Type} (r : Reason) : M α := fun _ => .error r

/-- A fresh unknown of a kind, that the expression at `at'` introduces. -/
def fresh (at' : Nat) (k : Kind) : M Ty := fun S =>
  let x := unknown S.origins.length
  .ok (.param x, { S with store := ⟨(x, k) :: S.store.opened, S.store.solved⟩, origins := (x, at') :: S.origins })

/-- The position of the expression that introduced an unknown. -/
def originOf (x : Name) : M Nat := fun S => .ok ((S.origins.lookup x).getD 0, S)

/-- As many fresh unknowns. -/
def freshes (at' : Nat) : Nat → M (List Ty)
  | 0 => pure []
  | n + 1 => do
    let τ ← fresh at' .any
    let τs ← freshes at' n
    pure (τ :: τs)

/-- Notes what the body must meet once its types are decided. -/
def later (P : Decls → TySubst → Prop) : M Unit := fun S =>
  .ok ((), { S with later := fun D ρ => S.later D ρ ∧ P D ρ })

/-- A type with what is decided of its unknowns. -/
def resolve (τ : Ty) : M Ty := fun S => .ok (τ.substTys S.store.solved, S)

/-- Makes the type of `t` its expected type. -/
def same (t : Term) (expected found : Ty) : M Unit := fun S =>
  match unify S.store found expected with
  | some s => .ok ((), { S with store := s })
  | none => .error (.mismatch t expected found)

/-- Checks the type of `t` against its expected type, to which `Never` converts
(declarations.never). -/
def fits (t : Term) (expected found : Ty) : M Unit := do
  if (← resolve found) = .never then pure () else same t expected found

/-- The kind of an open unknown. -/
def kindOf (τ : Ty) : M (Option Kind) := fun S => .ok ((S.store.openAt τ).map Prod.snd, S)

/-- The type of `t` where it must be known (types.known-types): a literal's open type takes its
default (numbers.literal-defaults), where `strict` stops instead, and any other open type is
E0312. -/
def known (strict : Bool) (t : Term) (τ : Ty) : M Ty := do
  let σ ← resolve τ
  match ← kindOf σ with
  | none => pure σ
  | some .any => fail (.unknown t)
  | some .int => if strict then fail (.defaulted t) else do same t .i64 σ; pure .i64
  | some .float => if strict then fail (.defaulted t) else do same t (.float .f64) σ; pure (.float .f64)

end Stilt.Inference
