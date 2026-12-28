import Stilt.Inference.Terms

/-!
# Patterns in inference

A pattern takes the type of what it matches apart, and gives the type of each name that it binds
(patterns.pattern-types). Where that type isn't known yet, the pattern makes it one: `(a, b)` a pair,
`Some(x)` an `Option`, and `0` an integer type. The types of the parts are then decided where the
type itself would have been.

The names of a pattern are already read here: which variant a bare name is depends on the type
known where it stands (patterns.variants-by-type), as `Stilt.Coverage.Written` states.
-/

namespace Stilt.Inference

/-- A type constructor that a pattern takes apart, with how many types it is applied to. -/
inductive Frame where
  | tuple (n : Nat)
  | record (R : Name) (n : Nat)
  | variant (T : Name) (n : Nat)
  | list

def Frame.arity : Frame → Nat
  | .tuple n | .record _ n | .variant _ n => n
  | .list => 1

/-- The type of a frame applied to types. -/
def Frame.make : Frame → List Ty → Ty
  | .tuple _, τs => .tuple τs
  | .record R _, τs => .record R τs
  | .variant T _, τs => .variant T τs
  | .list, τs => .list (τs.headD .never)

/-- The types that a type of the frame is applied to. -/
def Frame.parts? : Frame → Ty → Option (List Ty)
  | .tuple n, .tuple τs => if τs.length = n then some τs else none
  | .record R n, .record R' τs => if R' = R ∧ τs.length = n then some τs else none
  | .variant T n, .variant T' τs => if T' = T ∧ τs.length = n then some τs else none
  | .list, .list τ => some [τ]
  | _, _ => none

/-- Takes the type `τ` apart, or makes it a type of the frame where it isn't known yet: the unknowns
for its parts are the ones that it became, so an error of one that stays undecided is where the
error of `τ` would be. -/
def Frame.open (F : Frame) (t : Term) (τ : Ty) : M (List Ty) := do
  let σ ← resolve τ
  match F.parts? σ with
  | some τs => pure τs
  | none => match σ, ← kindOf σ with
    | .param x, some .any => do
      let o ← originOf x
      let τs ← freshes o F.arity
      same t σ (F.make τs)
      pure τs
    | _, _ => fail (.wrong t)

/-- Makes types equal, two by two, of two lists of one length. -/
def pairs (t : Term) : List Ty → List Ty → M Unit
  | τ :: τs, σ :: σs => do same t τ σ; pairs t τs σs
  | [], [] => pure ()
  | _, _ => fail (.wrong t)

variable (Sg : Sigs) (t : Term) (at' : Nat)

mutual

/-- The types of the names that a pattern of the match `t` binds, in their order, where it matches a
value of the type `τ` (patterns.pattern-types). A constant's pattern is left out. -/
def binds (τ : Ty) : Pattern → M (List Ty)
  | .wild => pure []
  | .bind _ => pure [τ]
  | .int n => do
    let σ ← fresh at' .int
    same t τ σ
    later fun _ ρ => ∃ k, σ.substTys ρ = .int k ∧ k.Contains n
    pure []
  | .bool _ => do same t τ .bool; pure []
  | .str _ => do same t τ .str; pure []
  | .unit => do same t τ .unit; pure []
  | .tuple ps => do
    let τs ← (Frame.tuple ps.length).open t τ
    bindsAll τs ps
  | .record R fs => match Sg.record R with
    | some r => if (fs.map Prod.fst).Nodup then do
        let τs ← (Frame.record R r.typeParams.length).open t τ
        bindsFields (r.fieldsAt τs) fs
      else fail (.wrong t)
    | none => fail (.wrong t)
  | .variant T C ps => match Sg.variant T with
    | some v => do
      let τs ← (Frame.variant T v.typeParams.length).open t τ
      match (v.ctorsAt τs).lookup C with
      | some σs => bindsAll σs ps
      | none => fail (.wrong t)
    | none => fail (.wrong t)
  | .or p q => if q.binders = p.binders then do
      let σs ← binds τ p
      let σs' ← binds τ q
      pairs t σs σs'
      pure σs
    else fail (.wrong t)
  | .list ps r => do
    let τs ← Frame.list.open t τ
    let σs ← bindsAll (List.replicate ps.length (τs.headD .never)) ps
    pure (σs ++ r.binders.map fun _ => .list (τs.headD .never))
  | .const _ _ => fail (.wrong t)

/-- As many patterns as types, each matching a value of its type. -/
def bindsAll : List Ty → List Pattern → M (List Ty)
  | [], [] => pure []
  | τ :: τs, p :: ps => do
    let σs ← binds τ p
    let σs' ← bindsAll τs ps
    pure (σs ++ σs')
  | _, _ => fail (.wrong t)

/-- The patterns of a record's fields, each matching the field's type. -/
def bindsFields (declared : List (Name × Ty)) : List (Name × Pattern) → M (List Ty)
  | [] => pure []
  | (f, p) :: fs => match declared.lookup f with
    | some τ => do
      let σs ← binds τ p
      let σs' ← bindsFields declared fs
      pure (σs ++ σs')
    | none => fail (.wrong t)

end

/-! ## Arms and fields -/

/-- The rows of a match's arms that count for exhaustiveness (`armRows`). -/
def Arms.rows : Arms → Rows
  | .nil => []
  | .cons p _ as => if p.hasConst then as.rows else [p] :: as.rows
  | .guarded _ _ _ as => as.rows

/-- The declared type of each field that a record literal gives, where each is declared. -/
def fieldTypes (declared : List (Name × Ty)) : List Name → Option (List Ty)
  | [] => some []
  | f :: fs => match declared.lookup f, fieldTypes declared fs with
    | some τ, some τs => some (τ :: τs)
    | _, _ => none

end Stilt.Inference
