import Stilt.Instances.Patterns

/-!
# Patterns of records without a name

`{ f, g: p }` matches an anonymous record, and `{ f, .. }` any record known to have the field `f`
(records.anonymous-patterns). `errors` gives what is wrong with such a pattern, from the fields that
the type it is matched against is known to have: an anonymous or a declared record's are all its
fields, and a type parameter's are those that its bound names.

`errors_nil` says which patterns are allowed. `fits_record` proves that one allowed on a record is
the record's pattern, and `fits_instance` that one allowed on a type parameter is the pattern of
every record that the parameter stands for. `other_fields` is why a pattern on a type parameter ends
with `..`: whatever its bound names, a record that meets it may have another field, which a
pattern without `..` would have to name.
-/

namespace Stilt.Coverage

variable {D : Decls}

/-- `{ f: p, … }`, or `{ f: p, …, .. }` when `rest` holds. A field `f` alone is `f: f`. -/
structure FieldsPat where
  fields : List (Name × Pattern)
  rest : Bool

/-- The fields that a type is known to have. -/
inductive Known where
  /-- Those of an anonymous or a declared record, all of them. -/
  | all (fields : List (Name × Ty))
  /-- Those that the bound of the type parameter `P` names. -/
  | bound (P : Name) (fields : List (Name × Ty))

def Known.fields : Known → List (Name × Ty)
  | .all fs | .bound _ fs => fs

/-- What the type `τ` is known to have, `none` for one that isn't known to be a record. -/
def knownFields (D : Decls) (scope : RowScope) : Ty → Option Known
  | .record R args => (D.record? R).map fun r => .all (r.fieldsAt args)
  | .param P => (scope.types.find? (·.name == P)).bind fun p => if p.fields = [] then none else some (.bound P p.fields)
  | _ => none

inductive FieldError where
  /-- E0316: a field matched twice. -/
  | twice (f : Name)
  /-- E0313: a field that the type isn't known to have. -/
  | noField (f : Name)
  /-- E0316: without `..`, a field that the pattern lacks. -/
  | lacks (f : Name)
  /-- E0316: without `..`, on a type parameter, whose bound doesn't name every field. -/
  | mayHaveMore (P : Name)
  deriving DecidableEq, Repr

/-- The names that stand a second time in a list. -/
def repeated : List Name → List Name
  | [] => []
  | f :: fs => if f ∈ fs then f :: repeated fs else repeated fs

/-- What is wrong with a pattern of fields (records.anonymous-patterns). -/
def FieldsPat.errors (p : FieldsPat) (k : Known) : List FieldError :=
  let names := p.fields.map Prod.fst
  let known := k.fields.map Prod.fst
  (repeated names).map .twice ++ (names.filter (· ∉ known)).map .noField ++
    if p.rest then [] else match k with
      | .all _ => (known.filter (· ∉ names)).map .lacks
      | .bound P _ => [.mayHaveMore P]

theorem repeated_nil : ∀ {fs : List Name}, repeated fs = [] ↔ fs.Nodup
  | [] => by simp [repeated]
  | f :: fs => by
    rw [repeated, List.nodup_cons]
    split <;> rename_i h
    · simp [h]
    · rw [repeated_nil]; simp [h]

/-- **The patterns allowed** (records.anonymous-patterns): each field once, each known, and, without
`..`, on a record alone, every one of its fields. -/
theorem errors_nil {p : FieldsPat} {k : Known} : p.errors k = [] ↔
    (p.fields.map Prod.fst).Nodup ∧ (∀ f ∈ p.fields.map Prod.fst, f ∈ k.fields.map Prod.fst) ∧
      (p.rest = false → ∃ fs, k = .all fs ∧ ∀ f ∈ fs.map Prod.fst, f ∈ p.fields.map Prod.fst) := by
  unfold FieldsPat.errors
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, repeated_nil, List.filter_eq_nil_iff, decide_eq_true_eq,
    Classical.not_not, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases p.rest <;> cases k <;>
    simp [Known.fields, List.filter_eq_nil_iff]

/-- Each field's pattern fits the type that the field is known to have. -/
abbrev FieldsPat.Fits (D : Decls) (p : FieldsPat) (k : Known) (σs : List Ty) : Prop :=
  FieldPatsFit D k.fields p.fields σs

/-- **A pattern of fields allowed on a record is the record's pattern**
(records.anonymous-patterns), with the names that its fields' patterns bind. -/
theorem fits_record {p : FieldsPat} {R : Name} {args : List Ty} {r : RecordDecl} {σs : List Ty}
    (hR : D.record? R = some r) (ha : args.length = r.typeParams.length)
    (hp : p.errors (.all (r.fieldsAt args)) = []) (hf : p.Fits D (.all (r.fieldsAt args)) σs) :
    PatFits D (.record R p.fields) (.record R args) σs :=
  .record hR ha (errors_nil.1 hp).1 hf

/-- Without `..`, it names each field of the record. -/
theorem names_every {p : FieldsPat} {fs : List (Name × Ty)} (hp : p.errors (.all fs) = []) (hr : p.rest = false) :
    ∀ f ∈ fs.map Prod.fst, f ∈ p.fields.map Prod.fst := by
  obtain ⟨_, h, hs⟩ := (errors_nil.1 hp).2.2 hr
  cases h
  exact hs

theorem mem_of_lookup_some {α : Type} {f : Name} {a : α} : ∀ {fs : List (Name × α)}, fs.lookup f = some a → (f, a) ∈ fs
  | (g, b) :: fs, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hg; cases h; rw [beq_iff_eq.1 hg]; exact .head _
    · exact .tail _ (mem_of_lookup_some h)

theorem fields_instance (hD : D.WellFormed) {s : TySubst} {known declared : List (Name × Ty)}
    (h : ∀ f τ, known.lookup f = some τ → declared.lookup f = some (τ.substTys s)) :
    ∀ {fps : List (Name × Pattern)} {σs : List Ty}, FieldPatsFit D known fps σs →
      FieldPatsFit D declared fps (σs.map (Ty.substTys s))
  | _, _, .nil => .nil
  | _, _, .cons hl hp hs => by
    rw [List.map_append]
    exact .cons (h _ _ hl) (hp.substTys s hD) (fields_instance hD h hs)

/-- **A pattern of fields allowed on a type parameter is the pattern of every record that the
parameter stands for** (records.anonymous-patterns and records.record-bounds): it fits it, and the
names it binds have the instances of the types that the bound gives. -/
theorem fits_instance (hD : D.WellFormed) {scope scope' : RowScope} {s : TySubst} (hs : s.Fits D scope scope')
    {P : TypeParam} (hP : P ∈ scope.types) {p : FieldsPat} (hp : p.errors (.bound P.name P.fields) = []) {σs : List Ty}
    (hf : p.Fits D (.bound P.name P.fields) σs) {R : Name} {args : List Ty}
    (hσ : s.lookup P.name = some (.record R args)) (hne : P.fields ≠ []) :
    PatFits D (.record R p.fields) ((Ty.param P.name).substTys s) (σs.map (Ty.substTys s)) := by
  have inst : ∀ fT ∈ P.fields, ∃ r, D.record? R = some r ∧ args.length = r.typeParams.length ∧
      (r.fieldsAt args).lookup fT.1 = some (fT.2.substTys s) := by
    intro fT hfT
    rcases hs.records P hP _ hσ fT hfT with ⟨_, _, r, h, hR, ha, hl⟩ | ⟨_, _, h, _⟩
    · cases h; exact ⟨r, hR, ha, hl⟩
    · cases h
  obtain ⟨fT, hfT⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨r, hR, ha, _⟩ := inst fT hfT
  have hτ : (Ty.param P.name).substTys s = .record R args := by simp [Ty.substTys, hσ]
  rw [hτ]
  refine .record hR ha (errors_nil.1 hp).1 (fields_instance hD (fun f τ hl => ?_) hf)
  obtain ⟨r', hR', _, hl'⟩ := inst (f, τ) (mem_of_lookup_some hl)
  rw [hR] at hR'; cases hR'
  exact hl'

/-- **Whatever the bound names, a record that meets it may have another field**
(records.anonymous-patterns): one with a further field `g`. So no pattern on a type parameter names
every field, and each ends with `..`. -/
theorem other_fields (fs : List (Name × Ty)) (τ : Ty) : ∃ g, g ∉ fs.map Prod.fst ∧
    ∀ f σ, fs.lookup f = some σ → (fs ++ [(g, τ)]).lookup f = some σ := by
  refine ⟨String.join (fs.map Prod.fst) ++ "x", fun h => ?_, fun f σ h => ?_⟩
  · have key : ∀ (l : List Name) (n : Name), n ∈ l → n.length ≤ (String.join l).length := by
      intro l
      induction l with
      | nil => intro n h; cases h
      | cons a l ih =>
        intro n h
        rw [String.join_cons, String.length_append]
        rcases List.mem_cons.1 h with rfl | h
        · omega
        · have := ih n h; omega
    have := key _ _ h
    rw [String.length_append] at this
    have : ("x" : String).length = 1 := rfl
    omega
  · rw [List.lookup_append, h]; rfl

/-! ## Examples -/

/-- `type Person = { name: str, age: i64 }`, whose fields an anonymous record of the same ones has. -/
def person : List (Name × Ty) := [("name", .str), ("age", .i64)]

/-- `{ name, age }` and `{ age, .. }` match one, and `{ age }` lacks `name` (E0316), as
`{ age, age, .. }` matches a field twice and `{ size, .. }` one that isn't there (E0313). -/
example : FieldsPat.errors ⟨[("name", .bind "name"), ("age", .bind "age")], false⟩ (.all person) = [] := by decide
example : FieldsPat.errors ⟨[("age", .bind "age")], true⟩ (.all person) = [] := by decide
example : FieldsPat.errors ⟨[("age", .bind "age")], false⟩ (.all person) = [.lacks "name"] := by decide
example : FieldsPat.errors ⟨[("age", .bind "a"), ("age", .bind "b")], true⟩ (.all person) = [.twice "age"] := by
  decide
example : FieldsPat.errors ⟨[("size", .wild)], true⟩ (.all person) = [.noField "size"] := by decide

/-- With `P: { age: i64, .. }`, `{ age, .. }` matches a `P`, and `{ age }` doesn't end as it must. -/
example : FieldsPat.errors ⟨[("age", .bind "age")], true⟩ (.bound "P" [("age", .i64)]) = [] := by decide
example : FieldsPat.errors ⟨[("age", .bind "age")], false⟩ (.bound "P" [("age", .i64)]) = [.mayHaveMore "P"] := by
  decide

end Stilt.Coverage
