import Stilt.Poly.PackPlaces
import Stilt.ValueParams.Equal

/-!
# What determines a pack at a use

A use of a function with a pack writes neither its types nor its packs: they come from the types of
the arguments, and from the type that the use is expected to have (variadics.pack-inference). A
spread stands among the elements of a tuple type or the parameters of a function type
(variadics.type-spreads), so what gives the pack is a list of types, `Elem.all`, that the types of
an argument, or of a closure's parameters, are to be.

`determined` proves that such a list gives the pack: its length from how many there are, and each of
its elements from the one at its place, so no two packs give a call the same types. `undetermined`
proves that where the list doesn't spread the pack, any pack gives it, which is why the use is then
E0312.

Missing from variadics.pack-inference: two spreads of one list, whose packs it doesn't tell apart,
and a spread inside the type of an element.
-/

namespace Stilt.Packs

/-- An element of a tuple type or a parameter of a function type: `τ`, or a spread `..τ` of the pack
`P`, in which `P` stands for one element of the pack. -/
inductive Elem where
  | one (τ : Ty)
  | spread (P : Name) (τ : Ty)

/-- What a use gives a function's type parameters and packs. -/
structure Given where
  types : TySubst
  packs : List (Name × List Ty)

def Given.pack (g : Given) (P : Name) : List Ty := (g.packs.lookup P).getD []

/-- The types that an element stands for at a use: a spread's, one for each element of its pack, with
the pack replaced by that element (variadics.type-spreads). -/
def Elem.at (g : Given) : Elem → List Ty
  | .one τ => [τ.substTys g.types]
  | .spread P τ => (g.pack P).map fun a => τ.substTys ((P, a) :: g.types)

/-- The types that the elements of a tuple type, or the parameters of a function type, stand for. -/
def Elem.all (g : Given) (es : List Elem) : List Ty := es.flatMap (Elem.at g)

theorem all_ones (g : Given) (τs : List Ty) : Elem.all g (τs.map .one) = τs.map (Ty.substTys g.types) := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    rw [List.map_cons, Elem.all, List.flatMap_cons, ← Elem.all, ih]; rfl

theorem all_append (g : Given) (es fs : List Elem) : Elem.all g (es ++ fs) = Elem.all g es ++ Elem.all g fs := by
  simp [Elem.all]

theorem all_around (g : Given) (before after : List Ty) (P : Name) (τ : Ty) :
    Elem.all g (before.map .one ++ .spread P τ :: after.map .one) = before.map (Ty.substTys g.types) ++
      ((g.pack P).map (fun a => τ.substTys ((P, a) :: g.types)) ++ after.map (Ty.substTys g.types)) := by
  rw [all_append, all_ones, Elem.all, List.flatMap_cons, ← Elem.all, all_ones]; rfl

/-- The pack's length is what the other elements leave of the list, so a closure's parameters give
it, written or not (variadics.pack-inference). -/
theorem pack_length {g : Given} {before after : List Ty} {P : Name} {τ : Ty} {as : List Ty}
    (h : Elem.all g (before.map .one ++ .spread P τ :: after.map .one) = as) :
    (g.pack P).length = as.length - (before.length + after.length) := by
  rw [all_around] at h
  have := congrArg List.length h
  simp only [List.length_append, List.length_map] at this
  omega

theorem pack_eq {P : Name} {τ : Ty} (hP : P ∈ τ.params) {s s' : TySubst} : ∀ {ts ts' : List Ty},
    ts.map (fun a => τ.substTys ((P, a) :: s)) = ts'.map (fun a => τ.substTys ((P, a) :: s')) → ts = ts'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | a :: ts, a' :: ts', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have := Ty.args_of_substTys_eq τ h.1 P hP
    simp only [Ty.substTys, List.lookup_cons, beq_self_eq_true, Option.getD_some] at this
    rw [this, pack_eq hP h.2]

/-- **The types that a list with a spread is to be determine the pack** (variadics.pack-inference),
and each type parameter that another element names, as they determine a type parameter
(types.no-type-arguments): two uses at which it stands for the same types give them the same. -/
theorem determined {g g' : Given} {before after : List Ty} {P : Name} {τ : Ty} (hP : P ∈ τ.params)
    (h : Elem.all g (before.map .one ++ .spread P τ :: after.map .one) =
      Elem.all g' (before.map .one ++ .spread P τ :: after.map .one)) :
    g.pack P = g'.pack P ∧ ∀ σ ∈ before ++ after, ∀ T ∈ σ.params,
      (Ty.param T).substTys g.types = (Ty.param T).substTys g'.types := by
  have hl : (g.pack P).length = (g'.pack P).length := by rw [pack_length h, pack_length (g := g') rfl]
  rw [all_around, all_around] at h
  obtain ⟨h₁, h⟩ := List.append_inj h (by simp)
  obtain ⟨h₂, h₃⟩ := List.append_inj h (by simp [hl])
  refine ⟨pack_eq hP h₂, fun σ hσ T hT => ?_⟩
  have key : ∀ {l : List Ty}, l.map (Ty.substTys g.types) = l.map (Ty.substTys g'.types) → σ ∈ l →
      (Ty.param T).substTys g.types = (Ty.param T).substTys g'.types := fun h hσ =>
    Ty.args_of_substTys_eq σ (List.map_inj_left.1 h σ hσ) T hT
  exact (List.mem_append.1 hσ).elim (key h₁) (key h₃)

/-- **Where no element spreads a pack, any pack will do**, so nothing determines it, and the use is
E0312 (variadics.pack-inference), as `count()` is for `fn count<..Ts>() -> i64`. -/
theorem undetermined {g : Given} {P : Name} : ∀ {es : List Elem}, (∀ τ, Elem.spread P τ ∉ es) → ∀ ts : List Ty,
    Elem.all { g with packs := (P, ts) :: g.packs } es = Elem.all g es
  | [], _, _ => rfl
  | e :: es, h, ts => by
    have hs := undetermined (g := g) (es := es) (fun τ hτ => h τ (.tail _ hτ)) ts
    have he : e.at { g with packs := (P, ts) :: g.packs } = e.at g := by
      cases e with
      | one τ => rfl
      | spread Q τ =>
        have hne : Q ≠ P := by rintro rfl; exact h τ (.head _)
        simp [Elem.at, Given.pack, List.lookup_cons, beq_false_of_ne hne]
    simp only [Elem.all, List.flatMap_cons] at hs ⊢
    rw [he, hs]

/-- Where two spreads stand side by side, as in `(..Ts, ..Us)`, the list doesn't determine the packs. -/
example : ∃ g g' : Given, Elem.all g [.spread "Ts" (.param "Ts"), .spread "Us" (.param "Us")] =
    Elem.all g' [.spread "Ts" (.param "Ts"), .spread "Us" (.param "Us")] ∧ g.pack "Ts" ≠ g'.pack "Ts" :=
  ⟨⟨[], [("Ts", [.i64])]⟩, ⟨[], [("Us", [.i64])]⟩, by rfl, by simp [Given.pack, List.lookup_cons]⟩

/-- `(str, ..Ts)` at `(str, i64, bool)`, as in `labeled("n", ("a", 1, true))`, has the pack
`(i64, bool)`, and `(..List<Ts>)` at `(List<i64>, List<str>)` the pack `(i64, str)`. -/
example : Elem.all ⟨[], [("Ts", [.i64, .bool])]⟩ [.one .str, .spread "Ts" (.param "Ts")] = [.str, .i64, .bool] := by
  rfl
example : Elem.all ⟨[], [("Ts", [.i64, .str])]⟩ [.spread "Ts" (.list (.param "Ts"))] = [.list .i64, .list .str] := by
  rfl

end Stilt.Packs
