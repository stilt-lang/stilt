import Stilt.Names.Methods

/-!
# What `T.shape()` and `T.name()` name

Both are found after the members of the type, and only in a module that names `std.meta`
(meta.shape-and-name). `ask` is that rule, over the lookup of members of `Stilt.Names.Methods`.

* `meta_changes_no_call`: a call of a member that the module sees keeps its meaning when the module
  names `std.meta`. A call through a trait that another module keeps private doesn't (`private_trait`).
* `hidden_unasked`: what another module keeps private never decides, neither what the query names
  nor whether it has an error.
* `parameter_answers`: in a generic body the bounds decide. What a bound gives, each type given for the
  parameter has. A member that only that type has takes no query of the body (`own_shape`).
-/

namespace Stilt.Staging.Queries

open Stilt.Names.Methods

/-- What `T.shape()` or `T.name()` names: a member of the type, or what `std.meta` gives. -/
inductive Asked where
  | member (c : Callee)
  | reflected
  deriving DecidableEq, Repr

/-- The queries of `std.meta`. -/
def queries : List String := ["shape", "name"]

/-- A type without its fields, which are members of its values. -/
def members (ty : Names.Methods.Ty) : Names.Methods.Ty := { ty with fields := [] }

/-- What `T.m()` names in the module `me`, for one of the two queries: a member of `T` that `me`
sees, then the query when `me` names `std.meta`, and otherwise what a call of no query names, an
error (meta.shape-and-name). -/
def ask (me : Mod) (scope : Names.Methods.Trait → Bool) (namesMeta : Bool) (ty : Names.Methods.Ty) (m : String) : Asked :=
  match visible me scope (members ty) m with
  | some c => .member c
  | none => if namesMeta && queries.contains m then .reflected else .member (resolve me scope (members ty) m)

variable {me : Mod} {scope : Names.Methods.Trait → Bool} {ty : Names.Methods.Ty} {m : String}

/-- In a module that doesn't name `std.meta`, the two are only what the members make them: for a type
without such a member, nothing, which is E0314. -/
theorem without_meta : ask me scope false ty m = .member (resolve me scope (members ty) m) := by
  unfold ask
  cases h : visible me scope (members ty) m with
  | none => rfl
  | some c => simp [resolve, h]

/-- **Naming `std.meta` changes no call of a member that the module sees** (meta.shape-and-name): the
type's own, a trait's, or those of several traits, which is E0319 either way. -/
theorem meta_changes_no_call {c : Callee} (h : visible me scope (members ty) m = some c) :
    ask me scope true ty m = ask me scope false ty m := by
  unfold ask
  rw [h]

/-- **What another module keeps private decides nothing** (meta.shape-and-name): with it or without
it, the query is the same, and it is never E0213. -/
theorem hidden_unasked (hm : m ∈ queries) :
    ask me scope true ty m = ask me scope true (ty.hide me) m ∧ ask me scope true ty m ≠ .member .hidden := by
  have hv := visible_hide me scope (members ty) m
  have hq : (true && queries.contains m) = true := by simpa using hm
  constructor
  · unfold ask
    rw [show members (ty.hide me) = Ty.hide me (members ty) from rfl, hv]
    simp only [hq, ite_true]
  · unfold ask
    simp only [hq, ite_true]
    cases h : visible me scope (members ty) m with
    | none => simp
    | some c =>
      rintro ⟨⟩
      unfold visible at h
      rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · simp at h
      · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
        · unfold among at h; split at h <;> simp at h
        · simp at h

/-- A type parameter, as a body knows it: what its bounds give, and nothing else. -/
def parameter (me : Mod) (bounds : List Names.Methods.Trait) : Names.Methods.Ty :=
  { home := me, own := [], impls := bounds.map fun t => ⟨t, me⟩ }

/-- **A generic body asks its bounds, and each instance answers** (meta.shape-and-name): a query on a
type parameter names the member of one bound, which each type that meets the bounds has an impl of,
or several bounds' (E0319), or the shape or the name of whatever type is given.

Missing from meta.shape-and-name: the text of a name, which is a diagnostic's, that the two apply to
each type that may stand before `.`, and constants of the names `shape` and `name`. -/
theorem parameter_answers {bounds : List Names.Methods.Trait} (hm : m ∈ queries) :
    (∃ t ∈ bounds, ask me scope true (parameter me bounds) m = .member (.trait ⟨t, me⟩) ∧ m ∈ t.members ∧
      ∀ ty : Names.Methods.Ty, (∀ b ∈ bounds, ∃ g ∈ ty.impls, g.trait = b) → ∃ g ∈ ty.impls, g.trait = t) ∨
    ask me scope true (parameter me bounds) m = .member .ambiguous ∨
    ask me scope true (parameter me bounds) m = .reflected := by
  have hq : (true && queries.contains m) = true := by simpa using hm
  unfold ask
  simp only [hq, ite_true]
  cases h : visible me scope (members (parameter me bounds)) m with
  | none => exact .inr (.inr rfl)
  | some c =>
    simp only [visible, members, parameter, List.find?_nil, Option.map_none, Option.none_or, List.contains_nil,
      Bool.false_eq_true, ite_false, Option.or_none] at h
    cases hl : (bounds.map fun t => (⟨t, me⟩ : Given)).filter fun g => g.seen me && g.gives scope m with
    | nil => rw [hl] at h; cases h
    | cons g l =>
      rw [hl] at h
      cases l with
      | cons => cases h; exact .inr (.inl rfl)
      | nil =>
        cases h
        have hg : g ∈ (bounds.map fun t => (⟨t, me⟩ : Given)).filter fun g => g.seen me && g.gives scope m := by
          rw [hl]; simp
        obtain ⟨hg, hs⟩ := List.mem_filter.1 hg
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
        simp only [Given.gives, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs
        exact .inl ⟨t, ht, rfl, hs.2.2, fun ty hty => hty t ht⟩

/-! ## Examples -/

private def shaped : Names.Methods.Trait := ⟨"Shaped", "a", true, ["shape"]⟩
private def drawing : Names.Methods.Ty :=
  { home := "a", own := [⟨"shape", "a", true⟩], impls := [], fields := ["name"] }

/-- `Drawing.shape()` is the type's own function, and `Drawing.name()` its name, though it has a field
`name`. Without `std.meta`, the second is E0314. -/
example : ask "b" (fun _ => true) true drawing "shape" = .member (.inherent ⟨"shape", "a", true⟩) ∧
    ask "b" (fun _ => true) true drawing "name" = .reflected ∧
    ask "b" (fun _ => true) false drawing "name" = .member .nothing := by decide

/-- In `fn f<T>()`, `T.shape()` is the shape of `T`, `Drawing` given for it too, and in
`fn f<T: Shaped>()` it is the bound's function. -/
theorem own_shape : ask "b" (fun _ => true) true (parameter "b" []) "shape" = .reflected ∧
    ask "b" (fun _ => true) true (parameter "b" [shaped]) "shape" = .member (.trait ⟨shaped, "b"⟩) := by decide

/-- A private `shape` of another module is E0213 where `std.meta` isn't named, and unseen where it
is. -/
example : let ty := { drawing with own := [⟨"shape", "a", false⟩] }
    ask "b" (fun _ => true) false ty "shape" = .member .hidden ∧
      ask "b" (fun _ => true) true ty "shape" = .reflected := by decide

/-- A call that reaches a private trait's `shape` becomes the query once the module names `std.meta`:
only a visible trait's is found first. -/
theorem private_trait : let hidden : Names.Methods.Trait := { shaped with isPub := false }
    let ty := { drawing with own := [], impls := [⟨hidden, "a"⟩] }
    ask "b" (fun _ => true) false ty "shape" = .member (.trait ⟨hidden, "a"⟩) ∧
      ask "b" (fun _ => true) true ty "shape" = .reflected := by decide

end Stilt.Staging.Queries
