import Stilt.Staging.InstanceParts
import Stilt.Staging.TypedUses

/-!
# What reflects, through the functions that a body names

A function reflects on a type parameter when it names the parameter's shape, or gives the parameter
to one that reflects (meta.reflects). `Reflects` is that fact, from the bodies of the calculus: what
each body reads itself is given, as `Reads`, and the uses that a body writes carry it to its callers.

A use gives types to the function that it names, and to the impls through which those types meet its
bounds: an impl's functions may reflect on its parameters. `Needs` gathers the types that code
gives so, each with what is read of it (`Reflection`), and `Held` the types of which the walk then asks a
shape.
-/

namespace Stilt.Staging

/-- How a function reflects on a type: on its parts or on it alone, and the traits that guard it
(meta.reflects). -/
structure Reflection where
  parts : Bool
  guards : List Name

/-- A scope with type parameters and nothing else. -/
def scopeOf (ps : List TypeParam) : RowScope := { RowScope.closed with types := ps }

/-- A type has an impl of a guard, as far as the parameters in scope tell. -/
def Reflection.Guarded (D : Decls) (ps : List TypeParam) (k : Reflection) (τ : Ty) : Prop :=
  ∃ G ∈ k.guards, Satisfies D (scopeOf ps) τ G

open Classical in
/-- The types that a function reads from `σ`: `σ` alone, or each type that it holds, up to those
with an impl of a guard (meta.types-without-shape). -/
def Held (D : Decls) (ps : List TypeParam) (k : Reflection) (σ ρ : Ty) : Prop :=
  if k.parts then Reaches D.shapeParts (fun τ => decide (k.Guarded D ps τ)) σ ρ else ρ = σ

/-- What each function reads itself: its parameters whose shapes its body names, and how. A body that
gives a fresh type of a parameter's shape to a function that reflects reads the parameter's parts. -/
abbrev Reads := Name → List (Name × Reflection)

variable (D : Decls) (S : Reads)

mutual

/-- `d` reflects on its parameter `q`: it reads its shape, or what it names is given a type that holds
`q` (meta.reflects). -/
inductive Reflects : FnDecl → Name → Reflection → Prop
  | reads {d : FnDecl} {q : Name} {k : Reflection} : (q, k) ∈ S d.name → Reflects d q k
  | gives {d : FnDecl} {q : Name} {k : Reflection} {σ : Ty} :
      Needs d.body.written σ k → Held D d.typeParams k σ (.param q) → Reflects d q k

/-- Code that writes `ws` gives `σ` to a function that reflects on it: one that it names, or one of an
impl by which a type that it gives meets a bound, or has a trait's method. -/
inductive Needs : List Written → Ty → Reflection → Prop
  | uses {ws : List Written} {f r : Name} {τs : List Ty} {ρs : List Row} {e : FnDecl} {σ : Ty} {k : Reflection} :
      .uses f τs ρs ∈ ws → D.fn? f = some e → Reflects e r k → (e.typeArgs τs).lookup r = some σ →
      Needs ws σ k
  | bound {ws : List Written} {f B : Name} {τs : List Ty} {ρs : List Row} {e : FnDecl} {q : TypeParam}
      {τ σ : Ty} {k : Reflection} :
      .uses f τs ρs ∈ ws → D.fn? f = some e → q ∈ e.typeParams → B ∈ q.bounds →
      PreludeTrait.ofName? B = none → (e.typeArgs τs).lookup q.name = some τ → Meets B τ σ k → Needs ws σ k
  | method {ws : List Written} {t m : Name} {τ σ : Ty} {k : Reflection} :
      .method t m τ ∈ ws → Meets t τ σ k → Needs ws σ k

/-- The impl of `B` for `τ` gives `σ`, an argument of `τ`, to a function that reflects on it: one of
its own, or one of an impl by which that argument meets a bound of its. -/
inductive Meets : Name → Ty → Ty → Reflection → Prop
  | member {B r : Name} {τ σ : Ty} {h : Head} {i : TraitImpl} {e : FnDecl} {k : Reflection} :
      τ.head? = some h → D.traitImpl? B h = some i → e ∈ i.members → Reflects e r k →
      (i.typeArgs τ.args).lookup r = some σ → Meets B τ σ k
  | bound {B B' : Name} {τ τ' σ : Ty} {h : Head} {i : TraitImpl} {q : TypeParam} {k : Reflection} :
      τ.head? = some h → D.traitImpl? B h = some i → q ∈ i.typeParams → B' ∈ q.bounds →
      PreludeTrait.ofName? B' = none → (i.typeArgs τ.args).lookup q.name = some τ' →
      Meets B' τ' σ k → Meets B τ σ k

end

/-- A type passes where it stands: it has an impl of a guard, or a shape. -/
def ReadPasses (ps : List TypeParam) (k : Reflection) (ρ : Ty) : Prop := k.Guarded D ps ρ ∨ (ρ.shape D).isSome = true

/-- Every type that a function reads from `σ` passes. -/
def AllPass (ps : List TypeParam) (k : Reflection) (σ : Ty) : Prop := ∀ ρ, Held D ps k σ ρ → ReadPasses D ps k ρ

/-- **The check of a program's instantiations** (meta.types-without-shape,
meta.unseen-instantiations): of each type that a body gives to a function that reflects, every type
read passes, or is a parameter of the body, which then reflects on it. `main` has no parameter. -/
structure ShapesSeen (p : Program) : Prop where
  main : ∀ σ k, Needs p.decls S p.main.written σ k → AllPass p.decls [] k σ
  fns : ∀ d ∈ p.decls.fns, ∀ σ k, Needs p.decls S d.body.written σ k → ∀ ρ, Held p.decls d.typeParams k σ ρ →
    ReadPasses p.decls d.typeParams k ρ ∨ ∃ q, ρ = .param q

end Stilt.Staging
