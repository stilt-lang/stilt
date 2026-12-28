/-!
# Where a polymorphic function type stands

A type as a program writes it, where a function type may declare type parameters of its own. Such a
type may be the type of a parameter, of a function or of a function type, of a record field or of a
variant's payload field, and nowhere else (polymorphism.placement). `Written.misplaced` gives those
that stand elsewhere, and `misplaced_nil` proves that it finds each of them. `Written.unused` and
`Written.shadowed` give the type parameters that a function type declares and doesn't name, and
those whose name is taken (polymorphism.function-types).
-/

namespace Stilt.Poly

/-- A written type: a name with its type arguments, a type parameter's among them; a tuple; or a
function type with the type parameters that it declares. Rows, modes and bounds are left out. -/
inductive Written where
  | name (n : String) (args : List Written)
  | tuple (elems : List Written)
  | fn (generics : List String) (params : List Written) (result : Written)

/-- What a written type is the type of. -/
inductive Position where
  /-- A function's parameter, or an impl's or a trait function's. -/
  | parameter
  /-- A parameter of a function type. -/
  | fnTypeParameter
  | recordField
  | payloadField
  | typeArgument
  /-- A function's result, or a function type's. -/
  | result
  /-- The annotation of a local or of a closure's parameter. -/
  | annotation
  | constant
  | tupleElement
  deriving DecidableEq, Repr

/-- The positions of a polymorphic function type (polymorphism.placement): four, and nowhere
else. -/
def Position.takesPoly : Position → Bool
  | .parameter | .fnTypeParameter | .recordField | .payloadField => true
  | _ => false

/-- Whether a type is a function type that declares type parameters. -/
def Written.isPoly : Written → Bool
  | .fn (_ :: _) _ _ => true
  | _ => false

mutual

/-- The polymorphic function types out of place in a type that stands at `p`, each E0340, with the
position where it stands (polymorphism.placement). -/
def Written.misplaced (p : Position) : Written → List Position
  | .name _ args => misplacedAll .typeArgument args
  | .tuple elems => misplacedAll .tupleElement elems
  | .fn generics params result =>
    (if generics ≠ [] ∧ p.takesPoly = false then [p] else []) ++
      misplacedAll .fnTypeParameter params ++ result.misplaced .result

def misplacedAll (p : Position) : List Written → List Position
  | [] => []
  | w :: ws => w.misplaced p ++ misplacedAll p ws

end

/-- `Stands p w q u`: the type `u` stands at the position `q` in the type `w`, which stands at
`p`. -/
inductive Stands : Position → Written → Position → Written → Prop
  | here {p : Position} {w : Written} : Stands p w p w
  | argument {p q : Position} {n : String} {args : List Written} {a u : Written} :
      a ∈ args → Stands .typeArgument a q u → Stands p (.name n args) q u
  | element {p q : Position} {elems : List Written} {a u : Written} :
      a ∈ elems → Stands .tupleElement a q u → Stands p (.tuple elems) q u
  | parameter {p q : Position} {gs : List String} {params : List Written} {r a u : Written} :
      a ∈ params → Stands .fnTypeParameter a q u → Stands p (.fn gs params r) q u
  | result {p q : Position} {gs : List String} {params : List Written} {r u : Written} :
      Stands .result r q u → Stands p (.fn gs params r) q u

mutual

theorem mem_misplaced {p q : Position} : ∀ {w : Written},
    q ∈ w.misplaced p ↔ ∃ u, Stands p w q u ∧ u.isPoly = true ∧ q.takesPoly = false
  | .name n args => by
    rw [Written.misplaced, mem_misplacedAll]
    constructor
    · rintro ⟨a, ha, u, hs, h⟩; exact ⟨u, .argument ha hs, h⟩
    · rintro ⟨u, hs, h⟩
      cases hs with
      | here => simp [Written.isPoly] at h
      | argument ha hs => exact ⟨_, ha, u, hs, h⟩
  | .tuple elems => by
    rw [Written.misplaced, mem_misplacedAll]
    constructor
    · rintro ⟨a, ha, u, hs, h⟩; exact ⟨u, .element ha hs, h⟩
    · rintro ⟨u, hs, h⟩
      cases hs with
      | here => simp [Written.isPoly] at h
      | element ha hs => exact ⟨_, ha, u, hs, h⟩
  | .fn gs params r => by
    rw [Written.misplaced, List.mem_append, List.mem_append, mem_misplacedAll, mem_misplaced]
    constructor
    · rintro ((h | ⟨a, ha, u, hs, h⟩) | ⟨u, hs, h⟩)
      · split at h
        · rename_i hp
          obtain rfl := List.mem_singleton.1 h
          cases gs with
          | nil => exact absurd rfl hp.1
          | cons => exact ⟨_, .here, rfl, hp.2⟩
        · cases h
      · exact ⟨u, .parameter ha hs, h⟩
      · exact ⟨u, .result hs, h⟩
    · rintro ⟨u, hs, h⟩
      cases hs with
      | here =>
        cases gs with
        | nil => simp [Written.isPoly] at h
        | cons => exact .inl (.inl (by simp [h.2]))
      | parameter ha hs => exact .inl (.inr ⟨_, ha, u, hs, h⟩)
      | result hs => exact .inr ⟨u, hs, h⟩

theorem mem_misplacedAll {p q : Position} : ∀ {ws : List Written},
    q ∈ misplacedAll p ws ↔ ∃ w ∈ ws, ∃ u, Stands p w q u ∧ u.isPoly = true ∧ q.takesPoly = false
  | [] => by simp [misplacedAll]
  | w :: ws => by
    rw [misplacedAll, List.mem_append, mem_misplaced, mem_misplacedAll]
    simp only [List.mem_cons, exists_eq_or_imp]

end

/-- **Where a polymorphic function type may stand** (polymorphism.placement): a type has no E0340
exactly when each polymorphic function type in it, at any depth, is the type of a function's
parameter, of a parameter of a function type, of a record field or of a payload field. -/
theorem misplaced_nil {p : Position} {w : Written} : w.misplaced p = [] ↔
    ∀ q u, Stands p w q u → u.isPoly = true → q.takesPoly = true := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h q u hs hu
    cases hq : q.takesPoly with
    | true => rfl
    | false => exact absurd (mem_misplaced.2 ⟨u, hs, hu, hq⟩) (h q)
  · rintro h q hq
    obtain ⟨u, hs, hu, hn⟩ := mem_misplaced.1 hq
    rw [h q u hs hu] at hn; cases hn

/-! ## The names of the type parameters -/

mutual

/-- The names that a type writes, but those that a function type in it declares. -/
def Written.names : Written → List String
  | .name n args => n :: namesAll args
  | .tuple elems => namesAll elems
  | .fn gs params r => (namesAll params ++ r.names).filter fun n => !gs.contains n

def namesAll : List Written → List String
  | [] => []
  | w :: ws => w.names ++ namesAll ws

end

mutual

/-- The type parameters that a function type declares and names in neither its parameter types nor
its result, each E0339 (polymorphism.function-types). -/
def Written.unused : Written → List String
  | .name _ args => unusedAll args
  | .tuple elems => unusedAll elems
  | .fn gs params r =>
    gs.filter (fun g => !(namesAll params ++ r.names).contains g) ++ unusedAll params ++ r.unused

def unusedAll : List Written → List String
  | [] => []
  | w :: ws => w.unused ++ unusedAll ws

end

mutual

/-- The type parameters that a function type declares with the name of one in scope, each E0208:
one of the function or the impl block around it, or of a function type around it
(polymorphism.function-types). Each is in scope in its function type alone. -/
def Written.shadowed (scope : List String) : Written → List String
  | .name _ args => shadowedAll scope args
  | .tuple elems => shadowedAll scope elems
  | .fn gs params r =>
    gs.filter scope.contains ++ shadowedAll (gs ++ scope) params ++ r.shadowed (gs ++ scope)

def shadowedAll (scope : List String) : List Written → List String
  | [] => []
  | w :: ws => w.shadowed scope ++ shadowedAll scope ws

end

end Stilt.Poly
