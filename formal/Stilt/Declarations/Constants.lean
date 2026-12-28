import Stilt.Ops

/-!
# Constants

Constant expressions (declarations.constant-expressions), and the value of a constant as the
pattern that matches the values equal to it (patterns.constants).
-/

namespace Stilt

/-- The integer operators of a constant expression, but for the unary `-`: `+`, `-`, `*`, `/`, `%`,
`+%`, `-%`, `*%`, `<<`, `>>`, `&`, `|`, `^` and the bitwise `!` (declarations.constant-arithmetic).
Arithmetic on floats, a comparison and an operator of `bool` aren't among them. -/
def Op.isIntegerOperator : Op → Bool
  | .arith .. | .wrapping .. | .shift .. | .bitwise .. | .complement _ => true
  | _ => false

/-- The integer that a pattern matches alone, if it is one. -/
def Pattern.int? : Pattern → Option Int
  | .int n => some n
  | _ => none

/-- What an integer operator computes from the integers that its operands' patterns match. -/
def Op.ofPatterns (o : Op) (ps : List Pattern) : Option Pattern :=
  match (ps.mapM Pattern.int?).map fun ns => o.compute (ns.map Scalar.int) with
  | some (.ok (.int n)) => some (.int n)
  | _ => none

mutual

/-- A constant expression as the pattern that matches the values equal to its value, the
constants it names read through `env`: literals, a unary `-` on an integer, the integer
operators, tuples, lists, records and variants (declarations.constant-expressions and patterns.constants). A float,
itself or in a part, has none: no pattern matches a float (patterns.floats). -/
def Expr.constPattern (env : Name → Option Pattern) : Expr → Option Pattern
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .unit => some .unit
  | .op (.str s) [] => some (.str s)
  | .op (.neg _) [e] =>
    match e.constPattern env with
    | some (.int n) => some (.int (-n))
    | _ => none
  | .op .tuple es => (exprsConstPatterns env es).map .tuple
  | .list _ es => (exprsConstPatterns env es).map (.list · .exact)
  | .record R _ fields => (fieldsConstPatterns env fields).map (.record R)
  | .variant T _ C es => (exprsConstPatterns env es).map (.variant T C)
  | .var x => env x
  | .op o es =>
    if o.isIntegerOperator then
      match exprsConstPatterns env es with
      | some ps => o.ofPatterns ps
      | none => none
    else none
  | _ => none

def exprsConstPatterns (env : Name → Option Pattern) : List Expr → Option (List Pattern)
  | [] => some []
  | e :: es =>
    match e.constPattern env, exprsConstPatterns env es with
    | some p, some ps => some (p :: ps)
    | _, _ => none

def fieldsConstPatterns (env : Name → Option Pattern) :
    List (Name × Expr) → Option (List (Name × Pattern))
  | [] => some []
  | (f, e) :: fields =>
    match e.constPattern env, fieldsConstPatterns env fields with
    | some p, some ps => some ((f, p) :: ps)
    | _, _ => none

end

mutual

/-- A constant expression (declarations.constant-expressions): a literal, a string's
without interpolation, a unary `-`, an integer operator, a tuple, a list, a record or a variant
of constant expressions, or another constant, which a constant's value names as a variable.
Arithmetic on floats, a comparison, an operator of `bool`, a call, a field access, a block, an
`if`, a closure, a function named as a value, a hole and anything else is E0326.

Missing from declarations.constant-expressions: E0326 at a trait's constant on `Self` that an
operand names in the trait. -/
inductive Expr.IsConstant : Expr → Prop
  | int {n : Int} : Expr.IsConstant (.int n)
  | bool {b : Bool} : Expr.IsConstant (.bool b)
  | unit : Expr.IsConstant .unit
  | str {s : String} : Expr.IsConstant (.op (.str s) [])
  | float {k : FloatTy} {m : Nat} {neg : Bool} {e : Nat} :
      Expr.IsConstant (.op (.float k m neg e) [])
  | neg {k : IntTy} {e : Expr} : Expr.IsConstant e → Expr.IsConstant (.op (.neg k) [e])
  | fneg {k : FloatTy} {e : Expr} : Expr.IsConstant e → Expr.IsConstant (.op (.fneg k) [e])
  | operator {o : Op} {es : List Expr} :
      o.isIntegerOperator = true → ExprsConstant es → Expr.IsConstant (.op o es)
  | tuple {es : List Expr} : ExprsConstant es → Expr.IsConstant (.op .tuple es)
  | list {τ : Ty} {es : List Expr} : ExprsConstant es → Expr.IsConstant (.list τ es)
  | record {R : Name} {args : List Ty} {fields : List (Name × Expr)} :
      FieldsConstant fields → Expr.IsConstant (.record R args fields)
  | variant {T : Name} {args : List Ty} {C : Name} {es : List Expr} :
      ExprsConstant es → Expr.IsConstant (.variant T args C es)
  | const {x : Name} : Expr.IsConstant (.var x)

inductive ExprsConstant : List Expr → Prop
  | nil : ExprsConstant []
  | cons {e : Expr} {es : List Expr} : Expr.IsConstant e → ExprsConstant es → ExprsConstant (e :: es)

inductive FieldsConstant : List (Name × Expr) → Prop
  | nil : FieldsConstant []
  | cons {f : Name} {e : Expr} {fields : List (Name × Expr)} :
      Expr.IsConstant e → FieldsConstant fields → FieldsConstant ((f, e) :: fields)

end

/-- The pattern of the constant `C` among constants listed the latest first, each naming
only those after it. -/
def constPatternIn : List ConstDecl → Name → Option Pattern
  | [], _ => none
  | c :: cs, C => if c.name = C then c.value.constPattern (constPatternIn cs) else constPatternIn cs C

/-- The value of the constant `C` as a pattern (patterns.constants). -/
def Decls.constPattern (D : Decls) (C : Name) : Option Pattern := constPatternIn D.consts.reverse C

end Stilt
