import Stilt.Modes.Types
import Stilt.Free

/-!
# The thread axes

Portability and contention, the two axes of modes.bindings-and-axes that read a binding's type
(modes.fixed-values, modes.contended-values and modes.mode-crossing). A binding is `fixed` when
its type holds a fixed type, `View<T>` in the calculus (views.fixed), and `contended` when its
type holds a `Shared<T>` (shared.std-sync); a closure literal is either when a binding it
captures is. The type's declaration is read once, never its values' history: no type of the
calculus has mutable heap state of its own, so a type holds what its declaration says.

A type holds itself and the parts of what it holds (cycles.can-form-cycle): a list's, a set's and
an array's elements, a map's keys and values, a tuple's elements, and a record's fields and a
variant's payloads, with its type arguments where they place them (`Decls.holdsPart`). An argument
that they place nowhere is no part of a value (`Decls.placed`), and a function type holds only
itself: what its parameters and result name, a call takes or gives. What a closure captures is no
part of its type: a closure literal's points read its captures (`closureAxis`), which
the scope of each point of a body knows (`AxisScope`). A `match` arm's binders carry no type
in the calculus, so they take the points of the value matched, which holds what they hold, and
the greatest points when the model can't tell that value's.
-/

namespace Stilt

namespace Decls

/-- For each declared type, whether it places each of its type parameters in a field or a payload,
at any depth. -/
abbrev Placed := List (Name × List Bool)

mutual

/-- The type parameters that a value of type `τ` holds a value of, where `P` says which of its own
each declared type places. -/
def placedIn (P : Placed) : Ty → List Name
  | .param T => [T]
  | .list e | .set e | .view e | .shared e => placedIn P e
  | .map κ σ => placedIn P κ ++ placedIn P σ
  | .tuple τs => placedInAll P none 0 τs
  | .record R args | .variant R args => placedInAll P (some ((P.lookup R).getD [])) 0 args
  | _ => []

/-- `placedIn` of the types of a list from the position `i`, or of those that `placed` picks. -/
def placedInAll (P : Placed) (placed : Option (List Bool)) (i : Nat) : List Ty → List Name
  | [] => []
  | τ :: τs =>
    (if placed.all (·.getD i false) then placedIn P τ else []) ++ placedInAll P placed (i + 1) τs

end

/-- One more round of `placed`: what the declarations place, given what `P` says of the types that
their fields and payloads name. -/
def placedRound (D : Decls) (P : Placed) : Placed :=
  D.records.map (fun r => (r.name, r.typeParams.map fun T =>
      r.fields.any fun f => (placedIn P f.2).contains T)) ++
    D.variants.map fun t => (t.name, t.typeParams.map fun T =>
      t.ctors.any fun c => c.2.any fun τ => (placedIn P τ).contains T)

/-- The least fixed point of `placedRound`, which adds a parameter in each round but the last. -/
def placedFrom (D : Decls) : Nat → Placed → Placed
  | 0, P => P
  | n + 1, P => let P' := D.placedRound P; if P' == P then P else D.placedFrom n P'

/-- Which of its type parameters each declared type places. -/
def placed (D : Decls) : Placed :=
  D.placedFrom ((D.records.map (·.typeParams.length)).sum +
    (D.variants.map (·.typeParams.length)).sum + 1) []

mutual

/-- Whether `τ` holds a type that `p` accepts, where `step` answers for the fields and payloads of
record and variant types, `seen` holds those on the way to `τ`, and `reads seen R i` says whether
the argument `i` of the declared type `R` is read as itself. A type reached again holds what its
first visit found, and what its arguments hold. -/
def holdsStep (D : Decls) (p : Ty → Bool) (reads : List Name → Name → Nat → Bool)
    (step : List Name → Ty → Bool) (seen : List Name) (τ : Ty) : Bool :=
  p τ || match τ with
    | .list e | .set e | .view e | .shared e => D.holdsStep p reads step seen e
    | .map κ σ => D.holdsStep p reads step seen κ || D.holdsStep p reads step seen σ
    | .tuple τs => D.holdsSteps p reads step seen (fun _ => true) 0 τs
    | .record R args =>
      D.holdsSteps p reads step seen (reads seen R) 0 args || (!seen.contains R &&
        match D.record? R with
        | some r => (r.fieldsAt args).any fun (_, σ) => step (R :: seen) σ
        | none => false)
    | .variant T args =>
      D.holdsSteps p reads step seen (reads seen T) 0 args || (!seen.contains T &&
        match D.variant? T with
        | some t => (t.ctorsAt args).any fun (_, σs) => σs.any (step (T :: seen))
        | none => false)
    | _ => false

/-- Whether some type of a list, from the position `i`, that `read` picks holds one that `p`
accepts. -/
def holdsSteps (D : Decls) (p : Ty → Bool) (reads : List Name → Name → Nat → Bool)
    (step : List Name → Ty → Bool) (seen : List Name) (read : Nat → Bool) (i : Nat) :
    List Ty → Bool
  | [] => false
  | τ :: τs => (read i && D.holdsStep p reads step seen τ) ||
      D.holdsSteps p reads step seen read (i + 1) τs

end

/-- Whether `τ` holds a type that `p` accepts, with `fuel` for the record and variant types on
the way. Each step into a declaration adds a new name, so fuel past the number of declared types
never runs out, and when it does the answer is the conservative one. -/
def holdsIn (D : Decls) (p : Ty → Bool) (reads : List Name → Name → Nat → Bool) :
    Nat → List Name → Ty → Bool
  | 0, _, _ => true
  | n + 1, seen, τ => D.holdsStep p reads (D.holdsIn p reads n) seen τ

/-- Whether `τ` is a type that `p` accepts or holds one at any depth: among its type arguments,
whether or not its declaration places them, its elements, and the fields and payloads of its
records and variants (patterns.constants-with-written-eq). -/
def holds (D : Decls) (p : Ty → Bool) (τ : Ty) : Bool :=
  D.holdsIn p (fun _ _ _ => true) (D.records.length + D.variants.length + 1) [] τ

/-- Whether `τ` holds a type that `p` accepts: itself, or a part of what it holds, as the
declarations state them, which it reads once, never a value's history (cycles.can-form-cycle and
modes.mode-crossing). An argument counts where the declaration places it: in the fields and
payloads at the first visit, and by `placed` when the type is reached again. -/
def holdsPart (D : Decls) (p : Ty → Bool) (τ : Ty) : Bool :=
  let P := D.placed
  D.holdsIn p (fun seen R i => seen.contains R && ((P.lookup R).getD []).getD i false)
    (D.records.length + D.variants.length + 1) [] τ

/-- Whether `τ` holds a `Shared<T>` (modes.contended-values). -/
def contended (D : Decls) (τ : Ty) : Bool :=
  D.holdsPart (fun | .shared _ => true | _ => false) τ

/-- Whether `τ` holds a fixed type, `View<T>` (modes.fixed-values and views.fixed). -/
def fixedTy (D : Decls) (τ : Ty) : Bool :=
  D.holdsPart (fun | .view _ => true | _ => false) τ

end Decls

/-- A binding's point on one thread axis, `fixed` or `contended` when `has` says so of its
type, and the greatest point when the model doesn't know its type. -/
def axisOf (has : Ty → Bool) : Option Ty → Bool
  | some τ => has τ
  | none => true

/-- These modes with the points on the thread axes: `fixed` when `fixed`, and `contended` when
`contended`. -/
def Modes.threads (m : Modes) (fixed contended : Bool) : Modes :=
  { m with portability := if fixed then .fixed else .portable,
           contention := if contended then .contended else .calm }

/-- What one thread axis knows of the bindings in scope, the newest first: whether each is at
the axis's greatest point. -/
abbrev AxisScope := List (Name × Bool)

/-- The point of a closure literal with parameters `ps`, result `r` and row `ρ`, in the scope
`scope`: its type's, or the greatest when a binding it captures is there, as a closure literal
that captures a `fixed` binding is `fixed` (modes.fixed-values), and one that captures a
`contended` binding `contended`. -/
def closureAxis (has : Ty → Bool) (scope : AxisScope) (ps : List Param) (r : Ty) (ρ : Row)
    (body : Expr) : Bool :=
  has (.fn (ps.map Param.sig) r ρ) || (captureOf ps body scope).any (·.2)

/-- The point of a binding of type `τ` whose initializer is `init`: a closure literal's when
it is one, its type's otherwise. -/
def bindingAxis (has : Ty → Bool) (scope : AxisScope) (τ : Ty) : Expr → Bool
  | .closure ps r ρ body => closureAxis has scope ps r ρ body
  | _ => has τ

/-- The point of an expression's value where the model can tell it: a variable's, a call's by
its result type, a literal's by its type, a closure literal's by its captures, and a part of a
value at most its whole's. -/
def Expr.axisOf? (has : Ty → Bool) (scope : AxisScope) : Expr → Option Bool
  | .var y | .move y => scope.lookup y
  | .call _ _ τ => some (has τ)
  | .list τ _ => some (has (.list τ))
  | .record R args _ => some (has (.record R args))
  | .variant T args _ _ => some (has (.variant T args))
  | .closure ps r ρ body => some (closureAxis has scope ps r ρ body)
  | .field e _ | .index e _ => e.axisOf? has scope
  | _ => none

/-- The scope of the part at position `n` of an expression in the scope `scope`, in the order
of `Stilt.Modes.Traverse`: a binding's body sees the binding, a closure literal's body its
parameters, a `when`'s block its names, and an arm its binders, which hold what the matched
value holds. -/
def axisChild (has : Ty → Bool) (scope : AxisScope) : Expr → Nat → AxisScope
  | .letIn y τ init _, 1 | .varIn y τ init _, 1 => (y, bindingAxis has scope τ init) :: scope
  | .for y τ _ _, 1 | .tryCatch _ τ y _ _, 1 => (y, has τ) :: scope
  | .closure ps _ _ _, _ => ps.map (fun p => (p.name, has p.type)) ++ scope
  | .held ns hs _, n =>
    if n == hs.length then ns.map (fun (y, τ) => (y, has τ)) ++ scope else scope
  | .match s _ arms, n + 1 =>
    let t := (s.axisOf? has scope).getD (axisOf has none)
    ((arms[n]?.map (·.binders)).getD []).map (·, t) ++ scope
  | _, _ => scope

/-- `Shared<T>` is contended (modes.contended-values). -/
theorem Decls.contended_shared (D : Decls) (u : Ty) : D.contended (.shared u) = true := by
  simp [Decls.contended, Decls.holdsPart, Decls.holdsIn, Decls.holdsStep]

/-- `View<T>` is fixed (views.fixed). -/
theorem Decls.fixedTy_view (D : Decls) (u : Ty) : D.fixedTy (.view u) = true := by
  simp [Decls.fixedTy, Decls.holdsPart, Decls.holdsIn, Decls.holdsStep]

end Stilt
