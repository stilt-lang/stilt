import Stilt.Counts.Machine
import Stilt.Semantics

/-!
# The types that a translation reads

A value of the machine has lost its type: `()`, `false` and 0 are one number. So `compile` gives
each variable a register and a type, and checks the type of each expression that it translates. It
reads a record's field and a variant's payload at the places that the declarations give them.
-/

namespace Stilt

namespace Counts

namespace Translate

/-- Where a variable is, and its type. -/
structure Slot where
  reg : Nat
  type : Ty

/-- The variables in scope, the newest first. -/
abbrev Slots := List (Name × Slot)

/-- The places where a `break` and a `continue` go, where one may stand. -/
abbrev Exits := Option Nat × Option Nat

/-- `x`, when the condition holds. -/
def ensure {α : Type} (c : Prop) [Decidable c] (x : Option α) : Option α := if c then x else none

theorem ensure_some {α : Type} {c : Prop} [Decidable c] {x : Option α} {a : α} :
    ensure c x = some a ↔ c ∧ x = some a := by
  unfold ensure; split <;> simp_all

/-! ## Functions -/

/-- A function of the machine: a declared one, or the body of a closure literal, which finds what
the literal captured before its arguments. -/
structure Lam where
  params : List Param
  result : Ty
  row : Row
  body : Expr
  caps : List (Name × Ty)

/-- What a translation knows: the declarations, and the closure literals of the program. -/
structure Known extends Decls where
  lams : List Lam

instance : Coe Known Decls := ⟨Known.toDecls⟩

def lamOf (d : FnDecl) : Lam := ⟨d.params, d.result, d.row, d.body, []⟩

/-- The machine's functions, after `main`. -/
def Known.codes (D : Known) : List Lam := D.fns.map lamOf ++ D.lams

/-- The function whose body is translated: the registers of its `inout` parameters, and the type of
what it returns. -/
structure Fn where
  outs : List Nat
  ret : Ty

/-- The parameters and the result of a function type. -/
def fnParts : Ty → Option (List (Mode × Ty) × Ty)
  | .fn ps τ _ => some (ps, τ)
  | _ => none

/-- Whether two types are one, or function types that differ by their rows, which the machine
doesn't have. -/
def alike (σ τ : Ty) : Bool := decide (σ = τ ∨ (fnParts σ).isSome ∧ fnParts σ = fnParts τ)

/-- The most parts that a value has: a position under it is an `i64`. -/
def most : Nat := 2 ^ 62

/-- The name that a record's value has, and its fields with their types. A tuple is a record whose
fields are its positions. -/
def fieldsOf (D : Decls) : Ty → Option (Name × List (Name × Ty))
  | .tuple τs => some (tupleName, positions τs)
  | .record R args => (D.record? R).map fun d => (R, d.fieldsAt args)
  | _ => none

/-- The position of a field, with its type. -/
def fieldAt (D : Decls) (σ : Ty) (f : Name) : Option (Nat × Ty) := do
  let (_, fs) ← fieldsOf D σ
  let k ← fs.findIdx? (·.1 == f)
  let g ← fs[k]?
  ensure (k < most) (some (k, g.2))

/-- The position of a variant among those of its type, which is the first word of its values, with
the types of its payload. -/
def ctorAt (D : Decls) (σ : Ty) (C : Name) : Option (Nat × List Ty) :=
  match σ with
  | .variant T args => do
    let d ← D.variant? T
    let k ← (d.ctorsAt args).findIdx? (·.1 == C)
    let c ← (d.ctorsAt args)[k]?
    ensure (k < most) (some (k, c.2))
  | _ => none

/-! ## Operations that make a new value -/

/-- The types that an operation of strings or numbers gives: numbers, Booleans, strings and lists of
them. -/
def made : Ty → Bool
  | .int _ | .bool | .str => true
  | .list τ => made τ
  | _ => false

/-- The integer type of these bounds. -/
def boundsOf (lo hi : Int) : Option IntTy :=
  [IntTy.i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64].find? fun k => k.min = lo ∧ k.max = hi

/-- The types of the operands and of the result of an operation on `n` operands, numbers, Booleans,
strings or lists of them, which gives a new value. `gs` are the types that the operands may have.
None is for an operation that reads or gives a float. -/
def madeSig (gs : List Ty) (n : Nat) : Op → Option (List Ty × Ty)
  | .not => some ([.bool], .bool)
  | .neg k => ensure (k.signed = true) (some ([.int k], .int k))
  | .arith _ k | .wrapping _ k | .bitwise _ k => some ([.int k, .int k], .int k)
  | .shift _ k k' => some ([.int k, .int k'], .int k)
  | .complement k => some ([.int k], .int k)
  | .compare _ k => some ([.int k, .int k], .bool)
  | .convert k k' => ensure (k'.min ≤ k.min ∧ k.max ≤ k'.max) (some ([.int k], .int k'))
  | .wrapTo k k' => some ([.int k], .int k')
  | .bcompare _ => some ([.bool, .bool], .bool)
  | .str _ => some ([], .str)
  | .concat => some (List.replicate n .str, .str)
  | .showInt k | .inBase k _ _ => some ([.int k], .str)
  | .showBool => some ([.bool], .str)
  | .pad .. | .strMap _ => some ([.str], .str)
  | .intMethod m k => some (.int k :: ((m.second k).map Ty.int).toList, .int (m.result k))
  | .parses _ | .fparses _ | .isEmpty | .strClass _ => some ([.str], .bool)
  | .parsed k => some ([.str], .int k)
  | .len | .charCount => some ([.str], .i64)
  | .slice => some ([.str, .i64, .i64], .str)
  | .replace _ => some ([.str, .str, .str], .str)
  | .count => some ([.str, .str], .i64)
  | .search _ | .scompare _ => some ([.str, .str], .bool)
  | .padStr _ => some ([.str, .i64, .str], .str)
  -- A literal is guessed to be an `i64`, so the other operand says the type.
  | .list (.range _) => match gs with
    | [.int k, .int k'] =>
      let k := if k = .i64 then k' else k
      some ([.int k, .int k], .list (.int k))
    | _ => none
  | .list .join => some ([.str, .list .str], .str)
  | .list .chars | .list .lines | .list .splitWhitespace | .list .nextLine =>
    some ([.str], .list .str)
  | .list .split => some ([.str, .str], .list .str)
  | .list .bytes => some ([.str], .list (.int .u8))
  | .list .codePoints => some ([.str], .list (.int .u32))
  | .list (.find _) => some ([.str, .str], .list .i64)
  | .list (.fromUtf8 false) => some ([.list (.int .u8)], .list .str)
  | .list (.fromUtf8 true) => some ([.list (.int .u8)], .str)
  | .list .fromCodePoint => some ([.int .u32], .list .str)
  | .list (.checked _ lo hi) => (boundsOf lo hi).map fun k => ([.int k, .int k], .list (.int k))
  | .list (.narrow lo hi) => match gs with
    | [.int k] => (boundsOf lo hi).map fun k' => ([.int k], .list (.int k'))
    | _ => none
  | _ => none

/-- The types of the operands and of the result of an operation that reads values of any type whole
and gives a string or a Boolean. -/
def readSig (gs : List Ty) : Op → Option (List Ty × Ty)
  | .showValue => match gs with
    | [σ] => some ([σ], .str)
    | _ => none
  | .structural _ _ => match gs with
    | [σ, _] => some ([σ, σ], .bool)
    | _ => none
  | .list .isEmpty => match gs with
    | [.list σ] => some ([.list σ], .bool)
    | _ => none
  | _ => none

/-- The types of the operands and of the result of an operation that `compute` does. -/
def wholeSig (gs : List Ty) (o : Op) : Option (List Ty × Ty) :=
  (madeSig gs gs.length o).or (readSig gs o)

/-! ## The types that `compile` guesses -/

mutual

/-- The type of an expression, where the calculus doesn't write it and nothing expects one. It is
only a guess: `comp` checks the expression at the type that this gives. -/
def guess (D : Decls) : Expr → Slots → Ty
  | .var x, Γ | .move x, Γ => match Γ.lookup x with
    | some s => s.type
    | none => .unit
  | .int _, _ => .i64
  | .bool _, _ => .bool
  | .record R args _, _ => .record R args
  | .variant T args _ _, _ => .variant T args
  | .list τ _, _ => .list τ
  | .op .tuple es, Γ => .tuple (guesses D es Γ)
  | .op (.list .len) _, _ => .i64
  | .op (.list .push) (e :: _), Γ => guess D e Γ
  | .op o es, Γ => match wholeSig (guesses D es Γ) o with
    | some (_, τ) => τ
    | none => .unit
  | .index e _, Γ => match guess D e Γ with
    | .list τ => τ
    | _ => .unit
  | .field e f, Γ => match fieldAt D (guess D e Γ) f with
    | some (_, τ) => τ
    | none => .unit
  | .letIn x τ _ b, Γ | .varIn x τ _ b, Γ => guess D b ((x, ⟨0, τ⟩) :: Γ)
  | .seq _ b, Γ => guess D b Γ
  | .if _ τ _ _, _ | .match _ τ _, _ | .call _ _ τ, _ => τ
  | .try e, Γ | .form _ e, Γ => guess D e Γ
  | .closure ps τ ρ _, _ => .fn (ps.map Param.sig) τ ρ
  | .fnRef f _ _, _ => match D.fn? f with
    | some d => .fn (d.params.map Param.sig) d.result d.row
    | none => .unit
  | _, _ => .unit

def guesses (D : Decls) : List Expr → Slots → List Ty
  | [], _ => []
  | e :: es, Γ => guess D e Γ :: guesses D es Γ

end

end Translate

end Counts

end Stilt
