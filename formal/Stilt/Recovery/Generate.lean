import Stilt.Recovery.Made
import Stilt.Recovery.Scalars

/-!
# Generating a value

The table of tests.composite-values, as a relation: `Gen D F s b τ g v g'` says that at size `s`
and budget `b`, a generator in the state `g` gives the value `v` of the type `τ`, and is left in
the state `g'`. The draws are made in the order that the table writes them.

What could be false is that the table always gives a value. A recursive type could ask for a
larger value at each step, and a variant without values could be drawn. `gen_exists`, in
`Stilt.Recovery.Generated`, proves that it doesn't happen: at a budget of 1 or more, components
have less budget, and at budget 0 a variant type's components are less deep. The value has its
type (tests.generable-types), and `Gen.unique` says that the draws alone decide it, so every
implementation runs the same cases.

The proof doesn't use that the type holds finitely many types: generating ends without it. That
rule is there so that a program holds the code of finitely many generators.

The floats are a parameter, `F`, since Lean doesn't compute with their bits.
-/

namespace Stilt.Recovery

/-- What a generator gives for floats: a value of each float type, from a size and a state. -/
structure Floats where
  gen : FloatTy → Nat → Word → FloatVal × Word
  typed : ∀ k s g, (gen k s g).1.type = k

/-- The budget of each of `k` components of a value of budget `b` (tests.composite-values): at
budget 0 it is 0, as subtraction stops there. -/
def share (b k : Nat) : Nat := (b - 1) / k

theorem share_lt {b : Nat} (h : 0 < b) (k : Nat) : share b k < b :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

/-- The characters of a string: for each, `below(4)` and the draw that it asks for. -/
def genChars : Nat → Word → List Char × Word
  | 0, g => ([], g)
  | n + 1, g =>
    let k := below 4 g
    let d := next k.2
    let r := genChars n d.2
    (Char.ofNat (genScalar k.1 d.1) :: r.1, r.2)

open Classical in
/-- The variants that a value of budget `b` may be of: those whose payload types all have values,
and at budget 0 the nearest of them (tests.composite-values). -/
noncomputable def choices (D : Decls) (τ : Ty) (b : Nat) (cs : List (Name × List Ty)) :
    List (Name × List Ty) :=
  cs.filter fun c =>
    if b = 0 then decide (∃ d, IsDepth D τ (d + 1) ∧ c.2.all (within D d) = true)
    else decide (∀ σ ∈ c.2, Ty.Inhabited D σ)

/-- The entries that keys and values, one after the other, make in a map: a key equal to an
earlier one replaces its value and keeps its place. -/
def entriesOf : List (Value × Value) → List Value → List (Value × Value)
  | es, k :: v :: vs => entriesOf (Entries.insert k v es) vs
  | es, _ => es

mutual

/-- One value (tests.generated-scalars and tests.composite-values).

Missing from tests.generated-scalars: the values of the float types, which are a parameter here. -/
inductive Gen (D : Decls) (F : Floats) (s : Nat) : Nat → Ty → Word → Value → Word → Prop
  | bool {b g} : Gen D F s b .bool g (.bool ((below 2 g).1 = 1)) (below 2 g).2
  | int {b k g} :
      Gen D F s b (.int k) g (.int (genInt k s (below 4 g).1 (next (below 4 g).2).1))
        (next (below 4 g).2).2
  | float {b k g} : Gen D F s b (.float k) g (.float (F.gen k s g).1) (F.gen k s g).2
  | str {b g} :
      Gen D F s b .str g (.str (String.ofList (genChars (below (s + 1) g).1 (below (s + 1) g).2).1))
        (genChars (below (s + 1) g).1 (below (s + 1) g).2).2
  | unit {b g} : Gen D F s b .unit g .unit g
  | tuple {b τs g vs g'} :
      GenAll D F s (share b τs.length) τs g vs g' → Gen D F s b (.tuple τs) g (.tuple vs) g'
  | record {b R args r g vs g'} :
      D.record? R = some r →
      GenAll D F s (share b (r.fieldsAt args).length) ((r.fieldsAt args).map Prod.snd) g vs g' →
      Gen D F s b (.record R args) g
        (.record R (((r.fieldsAt args).map Prod.fst).zip vs)) g'
  | list {b τ g vs g'} :
      GenAll D F s (share b (below (b + 1) g).1) (List.replicate (below (b + 1) g).1 τ)
        (below (b + 1) g).2 vs g' →
      Gen D F s b (.list τ) g (.list vs) g'
  | map {b κ τ g vs g'} :
      GenAll D F s (share b (2 * (below (b + 1) g).1))
        (List.replicate (below (b + 1) g).1 [κ, τ]).flatten (below (b + 1) g).2 vs g' →
      Gen D F s b (.map κ τ) g (.mapOf (entriesOf [] vs) none) g'
  | variant {b T args t g C σs vs g'} :
      D.variant? T = some t →
      (choices D (.variant T args) b (t.ctorsAt args))[
        (below (choices D (.variant T args) b (t.ctorsAt args)).length g).1]? = some (C, σs) →
      GenAll D F s (share b σs.length) σs
        (below (choices D (.variant T args) b (t.ctorsAt args)).length g).2 vs g' →
      Gen D F s b (.variant T args) g (.variant T C vs) g'

/-- The values of several components, in order. -/
inductive GenAll (D : Decls) (F : Floats) (s : Nat) :
    Nat → List Ty → Word → List Value → Word → Prop
  | nil {b g} : GenAll D F s b [] g [] g
  | cons {b τ τs g v g' vs g''} :
      Gen D F s b τ g v g' → GenAll D F s b τs g' vs g'' →
      GenAll D F s b (τ :: τs) g (v :: vs) g''

end

/-! ## The draws decide the value -/

mutual

/-- **The numbers that a case draws decide its values** (tests.property-cases): two
implementations that follow the tables run the same cases. -/
theorem Gen.unique {D : Decls} {F : Floats} {s : Nat} : ∀ {b τ g v g' w h'},
    Gen D F s b τ g v g' → Gen D F s b τ g w h' → v = w ∧ g' = h'
  | _, _, _, _, _, _, _, .bool, .bool | _, _, _, _, _, _, _, .int, .int
  | _, _, _, _, _, _, _, .float, .float | _, _, _, _, _, _, _, .str, .str
  | _, _, _, _, _, _, _, .unit, .unit => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .tuple h, .tuple h' => by
    obtain ⟨rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .record hr h, .record hr' h' => by
    cases hr.symm.trans hr'
    obtain ⟨rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .list h, .list h' => by
    obtain ⟨rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .map h, .map h' => by
    obtain ⟨rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .variant ht hc h, .variant ht' hc' h' => by
    cases ht.symm.trans ht'
    cases hc.symm.trans hc'
    obtain ⟨rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl⟩

theorem GenAll.unique {D : Decls} {F : Floats} {s : Nat} : ∀ {b τs g vs g' ws h'},
    GenAll D F s b τs g vs g' → GenAll D F s b τs g ws h' → vs = ws ∧ g' = h'
  | _, _, _, _, _, _, _, .nil, .nil => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, _, .cons h hs, .cons h' hs' => by
    obtain ⟨rfl, rfl⟩ := h.unique h'
    obtain ⟨rfl, rfl⟩ := hs.unique hs'
    exact ⟨rfl, rfl⟩

end

/-! ## The entries of a map -/

theorem EntriesMade.insert {D : Decls} {κ τ : Ty} {es : List (Value × Value)} {k v : Value}
    (h : EntriesMade D κ τ es) (hk : Made D κ k) (hv : Made D τ v) :
    EntriesMade D κ τ (Entries.insert k v es) := by
  unfold Entries.insert
  split
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    split
    · exact ⟨(h e' he').1, hv⟩
    · exact h e' he'
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact h e he
    · rw [List.mem_singleton.1 he]; exact ⟨hk, hv⟩

theorem entriesOf_made {D : Decls} {κ τ : Ty} : ∀ (n : Nat) {vs : List Value}
    {es : List (Value × Value)}, EntriesMade D κ τ es →
    MadeAll D (List.replicate n [κ, τ]).flatten vs → EntriesMade D κ τ (entriesOf es vs)
  | 0, _, _, h, hv => by cases hv; exact h
  | n + 1, _, _, h, hv => by
    rw [List.replicate_succ, List.flatten_cons] at hv
    cases hv with
    | cons hk hv =>
      cases hv with
      | cons hv hs => exact entriesOf_made n (es := Entries.insert _ _ _) (h.insert hk hv) hs

end Stilt.Recovery
