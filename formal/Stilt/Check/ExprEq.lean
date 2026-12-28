import Stilt.Check.DeclsBasics

/-!
# Equality of expressions

Whether two expressions are the same expression, with a proof when they are. The forms of the
library name functions that the export declares as the model writes them (`FnDecl.foldTree` and
`IterFn.decl`), and a read of a trait's constant holds the constant's value: to check such a form is
to compare what the program declares with what the form means.
-/

namespace Stilt

instance : DecidableEq Row := fun a b =>
  if h : Row.beq a b then isTrue (Row.eq_of_beq a h) else isFalse fun e => h (e ▸ Row.beq_refl a)

deriving instance DecidableEq for Param, TypeParam

namespace Check

/-- A comparison of `a` and `b`: a proof that they are equal, or nothing. -/
scoped notation:max "Same " a:max b:max => Option (PLift (a = b))

/-- A comparison that a decision settles. -/
def same {α : Type} [DecidableEq α] (a b : α) : Same a b := if h : a = b then some ⟨h⟩ else none

mutual

/-- Compares two patterns. -/
def samePattern : (p q : Pattern) → Same p q
  | .wild, .wild => some ⟨rfl⟩
  | .unit, .unit => some ⟨rfl⟩
  | .bind x, .bind y => do let ⟨h⟩ ← same x y; return ⟨by rw [h]⟩
  | .int m, .int n => do let ⟨h⟩ ← same m n; return ⟨by rw [h]⟩
  | .bool a, .bool b => do let ⟨h⟩ ← same a b; return ⟨by rw [h]⟩
  | .str s, .str t => do let ⟨h⟩ ← same s t; return ⟨by rw [h]⟩
  | .tuple ps, .tuple qs => do let ⟨h⟩ ← samePatterns ps qs; return ⟨by rw [h]⟩
  | .record R fps, .record S fqs => do
    let ⟨h⟩ ← same R S; let ⟨hs⟩ ← sameFieldPatterns fps fqs; return ⟨by rw [h, hs]⟩
  | .variant T C ps, .variant U E qs => do
    let ⟨h⟩ ← same (T, C) (U, E); let ⟨hs⟩ ← samePatterns ps qs; return ⟨by cases h; rw [hs]⟩
  | .or p q, .or p' q' => do
    let ⟨h⟩ ← samePattern p p'; let ⟨h'⟩ ← samePattern q q'; return ⟨by rw [h, h']⟩
  | .list ps r, .list qs r' => do
    let ⟨h⟩ ← same r r'; let ⟨hs⟩ ← samePatterns ps qs; return ⟨by rw [h, hs]⟩
  | .const C p, .const E q => do
    let ⟨h⟩ ← same C E; let ⟨h'⟩ ← samePattern p q; return ⟨by rw [h, h']⟩
  | _, _ => none

def samePatterns : (ps qs : List Pattern) → Same ps qs
  | [], [] => some ⟨rfl⟩
  | p :: ps, q :: qs => do
    let ⟨h⟩ ← samePattern p q; let ⟨hs⟩ ← samePatterns ps qs; return ⟨by rw [h, hs]⟩
  | _, _ => none

def sameFieldPatterns : (fps fqs : List (Name × Pattern)) → Same fps fqs
  | [], [] => some ⟨rfl⟩
  | (f, p) :: fps, (g, q) :: fqs => do
    let ⟨hf⟩ ← same f g; let ⟨h⟩ ← samePattern p q
    let ⟨hs⟩ ← sameFieldPatterns fps fqs; return ⟨by rw [hf, h, hs]⟩
  | _, _ => none

end

mutual

/-- Compares two expressions. -/
def sameExpr : (a b : Expr) → Same a b
  | .var x, .var y | .move x, .move y => do let ⟨h⟩ ← same x y; return ⟨by rw [h]⟩
  | .int m, .int n => do let ⟨h⟩ ← same m n; return ⟨by rw [h]⟩
  | .bool a, .bool b => do let ⟨h⟩ ← same a b; return ⟨by rw [h]⟩
  | .unit, .unit | .break, .break | .continue, .continue => some ⟨rfl⟩
  | .record R args fs, .record S args' gs => do
    let ⟨h⟩ ← same (R, args) (S, args'); let ⟨hs⟩ ← sameFields fs gs; return ⟨by cases h; rw [hs]⟩
  | .variant T args C es, .variant U args' E es' => do
    let ⟨h⟩ ← same (T, args, C) (U, args', E); let ⟨hs⟩ ← sameExprs es es'
    return ⟨by cases h; rw [hs]⟩
  | .list τ es, .list υ es' => do
    let ⟨h⟩ ← same τ υ; let ⟨hs⟩ ← sameExprs es es'; return ⟨by rw [h, hs]⟩
  | .op o es, .op o' es' => do
    let ⟨h⟩ ← same o o'; let ⟨hs⟩ ← sameExprs es es'; return ⟨by rw [h, hs]⟩
  | .view es, .view es' => do let ⟨hs⟩ ← sameExprs es es'; return ⟨by rw [hs]⟩
  | .field a f, .field b g => do
    let ⟨h⟩ ← same f g; let ⟨h'⟩ ← sameExpr a b; return ⟨by rw [h, h']⟩
  | .index a i, .index b j | .seq a i, .seq b j | .while a i, .while b j => do
    let ⟨h⟩ ← sameExpr a b; let ⟨h'⟩ ← sameExpr i j; return ⟨by rw [h, h']⟩
  | .fnRef f τs ρs, .fnRef g υs σs => do
    let ⟨h⟩ ← same (f, τs, ρs) (g, υs, σs); return ⟨by cases h; rfl⟩
  | .method Tr m τ, .method Tr' m' τ' => do
    let ⟨h⟩ ← same (Tr, m, τ) (Tr', m', τ'); return ⟨by cases h; rfl⟩
  | .closure ps r ρ a, .closure qs s σ b => do
    let ⟨h⟩ ← same (ps, r, ρ) (qs, s, σ); let ⟨h'⟩ ← sameExpr a b; return ⟨by cases h; rw [h']⟩
  | .call f as τ, .call g bs υ => do
    let ⟨h⟩ ← same τ υ; let ⟨h'⟩ ← sameExpr f g; let ⟨hs⟩ ← sameArgs as bs
    return ⟨by rw [h, h', hs]⟩
  | .letIn x τ a i, .letIn y υ b j | .varIn x τ a i, .varIn y υ b j
  | .for x τ a i, .for y υ b j => do
    let ⟨h⟩ ← same (x, τ) (y, υ); let ⟨h'⟩ ← sameExpr a b; let ⟨h''⟩ ← sameExpr i j
    return ⟨by cases h; rw [h', h'']⟩
  | .assign ⟨x, p⟩ a, .assign ⟨y, q⟩ b => do
    let ⟨h⟩ ← same x y; let ⟨hp⟩ ← samePath p q; let ⟨h'⟩ ← sameExpr a b
    return ⟨by rw [h, hp, h']⟩
  | .if c τ a b, .if c' τ' a' b' => do
    let ⟨h⟩ ← same τ τ'; let ⟨hc⟩ ← sameExpr c c'; let ⟨ha⟩ ← sameExpr a a'; let ⟨hb⟩ ← sameExpr b b'
    return ⟨by rw [h, hc, ha, hb]⟩
  | .match a τ as, .match b υ bs => do
    let ⟨h⟩ ← same τ υ; let ⟨h'⟩ ← sameExpr a b; let ⟨hs⟩ ← sameArms as bs
    return ⟨by rw [h, h', hs]⟩
  | .raise a, .raise b | .try a, .try b | .loop a, .loop b | .return a, .return b => do
    let ⟨h⟩ ← sameExpr a b; return ⟨by rw [h]⟩
  | .tryCatch a E x i τ, .tryCatch b F y j υ => do
    let ⟨h⟩ ← same (E, x, τ) (F, y, υ); let ⟨h'⟩ ← sameExpr a b; let ⟨h''⟩ ← sameExpr i j
    return ⟨by cases h; rw [h', h'']⟩
  | .perform o a, .perform o' b => do
    let ⟨h⟩ ← same o o'; let ⟨h'⟩ ← sameExpr a b; return ⟨by rw [h, h']⟩
  | .withH E c a i, .withH F d b j => do
    let ⟨h⟩ ← same (E, c) (F, d); let ⟨h'⟩ ← sameExpr a b; let ⟨h''⟩ ← sameExpr i j
    return ⟨by cases h; rw [h', h'']⟩
  | .held ns hs a, .held ns' hs' b => do
    let ⟨h⟩ ← same ns ns'; let ⟨hs⟩ ← sameExprs hs hs'; let ⟨h'⟩ ← sameExpr a b
    return ⟨by rw [h, hs, h']⟩
  | .form k a, .form k' b => do
    let ⟨h⟩ ← same k k'; let ⟨h'⟩ ← sameExpr a b; return ⟨by rw [h, h']⟩
  | _, _ => none

def sameExprs : (as bs : List Expr) → Same as bs
  | [], [] => some ⟨rfl⟩
  | a :: as, b :: bs => do
    let ⟨h⟩ ← sameExpr a b; let ⟨hs⟩ ← sameExprs as bs; return ⟨by rw [h, hs]⟩
  | _, _ => none

def sameFields : (fs gs : List (Name × Expr)) → Same fs gs
  | [], [] => some ⟨rfl⟩
  | (f, a) :: fs, (g, b) :: gs => do
    let ⟨hf⟩ ← same f g; let ⟨h⟩ ← sameExpr a b; let ⟨hs⟩ ← sameFields fs gs
    return ⟨by rw [hf, h, hs]⟩
  | _, _ => none

def sameArgs : (as bs : List Arg) → Same as bs
  | [], [] => some ⟨rfl⟩
  | .value a :: as, .value b :: bs => do
    let ⟨h⟩ ← sameExpr a b; let ⟨hs⟩ ← sameArgs as bs; return ⟨by rw [h, hs]⟩
  | .inout ⟨x, p⟩ :: as, .inout ⟨y, q⟩ :: bs => do
    let ⟨h⟩ ← same x y; let ⟨hp⟩ ← samePath p q; let ⟨hs⟩ ← sameArgs as bs
    return ⟨by rw [h, hp, hs]⟩
  | _, _ => none

def samePath : (ps qs : List Projection) → Same ps qs
  | [], [] => some ⟨rfl⟩
  | .field f :: ps, .field g :: qs => do
    let ⟨h⟩ ← same f g; let ⟨hs⟩ ← samePath ps qs; return ⟨by rw [h, hs]⟩
  | .index i :: ps, .index j :: qs => do
    let ⟨h⟩ ← sameExpr i j; let ⟨hs⟩ ← samePath ps qs; return ⟨by rw [h, hs]⟩
  | _, _ => none

def sameArms : (as bs : List Arm) → Same as bs
  | [], [] => some ⟨rfl⟩
  | ⟨p, xs, g, a⟩ :: as, ⟨q, ys, g', b⟩ :: bs => do
    let ⟨hp⟩ ← samePattern p q; let ⟨hx⟩ ← same xs ys; let ⟨hg⟩ ← sameGuard g g'
    let ⟨h⟩ ← sameExpr a b; let ⟨hs⟩ ← sameArms as bs; return ⟨by rw [hp, hx, hg, h, hs]⟩
  | _, _ => none

def sameGuard : (g g' : Option Expr) → Same g g'
  | none, none => some ⟨rfl⟩
  | some a, some b => do let ⟨h⟩ ← sameExpr a b; return ⟨by rw [h]⟩
  | _, _ => none

end

/-- Compares two functions. -/
def sameFn (d d' : FnDecl) : Same d d' := do
  let ⟨h⟩ ← same (d.name, d.typeParams, d.rowParams, d.params) (d'.name, d'.typeParams, d'.rowParams, d'.params)
  let ⟨h'⟩ ← same (d.result, d.row, d.limits) (d'.result, d'.row, d'.limits)
  let ⟨hb⟩ ← sameExpr d.body d'.body
  return ⟨by cases d; cases d'; cases h; cases h'; cases hb; rfl⟩

/-- That the program declares a function as the model writes it. -/
def declares? (D : Decls) (f : Name) (d : FnDecl) : Checked (D.fn? f = some d) :=
  match h : D.fn? f with
  | some d' => match sameFn d' d with
    | some ⟨e⟩ => .ok ⟨by rw [e]⟩
    | none => .error s!"`{f}` isn't declared as the model writes it"
  | none => .error s!"`{f}` isn't declared"

end Check

end Stilt
