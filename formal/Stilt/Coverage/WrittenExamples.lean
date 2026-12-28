import Stilt.Coverage.Positions

/-!
# Written patterns on the Reference's examples
-/

namespace Stilt.Coverage.Examples

def expr : VariantDecl := ⟨"ebnf.Expr", [("Seq", [.list (.variant "ebnf.Expr" [])]),
  ("Alt", [.list (.variant "ebnf.Expr" [])]),
  ("Opt", [.variant "ebnf.Expr" []]), ("Lit", [.str]), ("Empty", [])], [], []⟩
def shape : VariantDecl := ⟨"Shape", [("Circle", [.float .f64]), ("Square", [.float .f64])], [], []⟩
def length : VariantDecl := ⟨"units.Length", [("Meters", [.float .f64])], [], []⟩
def option : VariantDecl := ⟨optionName, [("None", []), ("Some", [.param "T"])], ["T"], []⟩

def program : Decls := ⟨[], [expr, shape, length, option], [], [], [], [], [], []⟩

/-- The names in scope of a module that declares `Shape` and imports `ebnf` and `units`, whose
variants it names with their modules. -/
def scope : Name → Option InScope
  | "Circle" | "Square" => some (.variant "Shape")
  | "None" | "Some" => some (.variant optionName)
  | "LIMIT" => some (.const (.int 10))
  | _ => none

abbrev ebnf : Ty := .variant "ebnf.Expr" []
abbrev optional (τ : Ty) : Ty := .variant optionName [τ]

def fails (τ : Option Ty) (w : WPat) (u : Unread) : Bool :=
  match w.read program scope τ with
  | .ok _ => false
  | .error v => decide (v = u)

/-- `match e { Seq(items) => … }` with `e: ebnf.Expr` reads `Seq` as `ebnf.Seq`, and a nested
`Opt(Lit(s))` reads `Lit` against the payload's type (patterns.variants-by-type). -/
example : (WPat.name "Seq" [.bind "items"]).read program scope (some ebnf) =
    .ok (.variant "ebnf.Expr" "Seq" [.bind "items"]) := by rfl
example : (WPat.name "Some" [.name "Opt" [.name "Lit" [.bind "s"]]]).read program scope (some (optional ebnf)) =
    .ok (.variant optionName "Some" [.variant "ebnf.Expr" "Opt" [.variant "ebnf.Expr" "Lit" [.bind "s"]]]) := by rfl

/-- `Sq(items)` is E0211 at `Sq`, and so is the `Lt` of `Opt(Lt(s))`. The closure `|Lit(s)| s.len()`,
whose parameter has no known type, is E0211 at `Lit` (patterns.unknown-variants). -/
example : fails (some ebnf) (.name "Sq" [.bind "items"]) (.unknown "Sq") = true := by decide +kernel
example : fails (some ebnf) (.name "Opt" [.name "Lt" [.bind "s"]]) (.unknown "Lt") = true := by decide +kernel
example : fails none (.name "Lit" [.bind "s"]) (.unknown "Lit") = true := by decide +kernel

/-- Without a known type, a name is what is in scope: `|Circle(r)| r` reads the module's `Circle`. -/
example : (WPat.name "Circle" [.bind "r"]).read program scope none = .ok (.variant "Shape" "Circle" [.bind "r"]) := by
  rfl

/-! ## Positions -/

def head (τ : Option Ty) (w : WPat) (why : Option Misplaced) : Bool :=
  match readHead program scope τ w with
  | .ok _ => why.isNone
  | .error e => decide (why = some e)

/-- E0321: `let Circle(r) = s`, `let (Circle(r) | Square(r)) = s`, though its alternatives cover the
type, `for Square(side) in shapes`, `let [x, ..] = xs`, `let 0 = n` and `for Lit(s) in es`
(patterns.irrefutable-positions). -/
example : head (some (.variant "Shape" [])) (.name "Circle" [.bind "r"]) (some .refutable) = true := by decide +kernel
example : head (some (.variant "Shape" [])) (.or (.name "Circle" [.bind "r"]) (.name "Square" [.bind "r"]))
    (some .refutable) = true := by decide +kernel
example : head (some (.list .i64)) (.list [.bind "x"] .any) (some .refutable) = true := by decide +kernel
example : head (some .i64) (.int 0) (some .refutable) = true := by decide +kernel
example : head (some ebnf) (.name "Lit" [.bind "s"]) (some .refutable) = true := by decide +kernel

/-- A variant of a type with one variant is irrefutable, and so are `[..rest]`, `(x, _)` and an
or-pattern with an irrefutable alternative. -/
example : head (some (.variant "units.Length" [])) (.name "Meters" [.bind "m"]) none = true := by decide +kernel
example : head (some (.list .i64)) (.list [] (.bind "rest")) none = true := by decide +kernel
example : head (some (.tuple [.i64, .str])) (.tuple [.bind "x", .wild]) none = true := by decide +kernel
example : head (some .i64) (.or (.int 0) .wild) none = true := by decide +kernel

/-- `let Some(n) = (o else p)`, with `o: Option<Option<i64>>`, has a parenthesized `else`, so its
pattern stands without one, against the `Option<i64>` that the parentheses hold: E0321. -/
example : head (some (optional .i64)) (.name "Some" [.bind "n"]) (some .refutable) = true := by decide +kernel

/-! ## An `else` after a pattern -/

/-- What `let P = e else x` means: 0 for a let-else, 1 for the fallback. -/
def means (annotation : Option Ty) (σ : Ty) (w : WPat) : Except Misplaced Nat :=
  (readLet program scope annotation σ true w).map fun
    | .letElse _ => 0
    | _ => 1

def isOk (n : Nat) : Except Misplaced Nat → Bool
  | .ok m => decide (m = n)
  | .error _ => false

def isError (e : Misplaced) : Except Misplaced Nat → Bool
  | .ok _ => false
  | .error e' => decide (e' = e)

/-- `let Some(n) = o else return` is a let-else, and `let n = o else 0` a fallback. -/
example : isOk 0 (means none (optional .i64) (.name "Some" [.bind "n"])) = true := by decide +kernel
example : isOk 1 (means none (optional .i64) (.bind "n")) = true := by decide +kernel

/-- `let Meters(m) = found else units.Meters(0.0)`, with `found: Option<units.Length>`, is a fallback:
`Option` has no variant `Meters`, and the `Length` inside has that one variant alone. A name that the
`Length` doesn't have either, `Metres`, is E0211, and `let Lit(s) = o else e`, with
`o: Option<ebnf.Expr>`, is E0321, since an `Expr` has other variants. -/
example : isOk 1 (means none (optional (.variant "units.Length" [])) (.name "Meters" [.bind "m"])) = true := by
  decide +kernel
example : isError (.unread (.unknown "Metres"))
    (means none (optional (.variant "units.Length" [])) (.name "Metres" [.bind "m"])) = true := by decide +kernel
example : isError .refutable (means none (optional ebnf) (.name "Lit" [.bind "s"])) = true := by decide +kernel

/-- `let (a, b) = pair else (0, 0)`, with `pair: Option<(i64, i64)>`, is a fallback whose pattern is
matched against the tuple, and `let n = 1 else 0` is E0311. -/
example : isOk 1 (means none (optional (.tuple [.i64, .i64])) (.tuple [.bind "a", .bind "b"])) = true := by
  decide +kernel
example : isError .notOption (means none .i64 (.bind "n")) = true := by decide +kernel

end Stilt.Coverage.Examples
