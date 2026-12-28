import Stilt.Show
import Stilt.Soundness.Values

/-!
# Anonymous records

An anonymous record type, `{ f: T, g: U }`, is in the calculus a record declaration named by
the type's own text (`anonymousName`), which no declared record's name is, as the export writes
it: so it is a record of the calculus in every other respect, its literals record literals
(`HasType.record`) and its fields read and written as a record's are. What the calculus states
of it beside a declared record's rules is `Decls.AnonymousRecords`, which `Program.Accepted`
checks, and what that promises is `Decls.AnonymousKept`: types of the same fields are one type,
and every value of one holds its fields in the alphabetical order of their names, the order in
which it is compared, hashed and shown (records.field-order).
-/

namespace Stilt

/-- The record declarations of anonymous record types (records.anonymous-types), each named by
its own text, `{ f: T, … }`, which no declared record's name is:

* it has one field or more, so `{}` is no type, each field named once (E0316), as every
  record's are (`Decls.WellFormed`), and it has no type parameters;
* its fields are declared in the alphabetical order of their names, by their bytes, whatever
  order the program writes them in, so its structural impls take them in that order
  (records.field-order);
* two of the same field names with the same types, in any order, are one declaration, so one
  type, and none is a declared record, whose name is no anonymous record's, whatever their
  fields (`Decls.AnonymousRecords.same_type`);
* it has no home module (records.no-home): no `impl` block is of it, so it has no inherent
  function, and no trait impl is for it, so it has only the structural impls. -/
structure Decls.AnonymousRecords (D : Decls) : Prop where
  fields : ∀ r ∈ D.records, anonymousName r.name = true → r.fields ≠ [] ∧ r.typeParams = []
  sorted : ∀ r ∈ D.records, anonymousName r.name = true → (r.fields.map Prod.fst).Pairwise (· < ·)
  same : ∀ r ∈ D.records, ∀ r' ∈ D.records, anonymousName r.name = true →
    anonymousName r'.name = true → r.fields.Perm r'.fields → r.name = r'.name
  noInherent : ∀ i ∈ D.impls, anonymousName i.type = false
  noImpls : ∀ i ∈ D.traitImpls, ∀ R, i.type = .record R → anonymousName R = false

/-- The record that `D.record? R` finds is named `R`. -/
theorem Decls.record?_name {D : Decls} {R : Name} {r : RecordDecl} (h : D.record? R = some r) :
    r ∈ D.records ∧ r.name = R := by
  simp only [Decls.record?] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Two anonymous record types whose declarations have the same fields with the same types, in
any order, are the same type (records.anonymous-types). -/
theorem Decls.AnonymousRecords.same_type {D : Decls} (h : D.AnonymousRecords) {R R' : Name}
    {r r' : RecordDecl} (hr : D.record? R = some r) (hr' : D.record? R' = some r')
    (ha : anonymousName R = true) (ha' : anonymousName R' = true) (hp : r.fields.Perm r'.fields) :
    Ty.record R [] = Ty.record R' [] := by
  obtain ⟨hm, rfl⟩ := Decls.record?_name hr
  obtain ⟨hm', rfl⟩ := Decls.record?_name hr'
  rw [h.same r hm r' hm' ha ha' hp]

/-- The names of a typed record's fields are the declared ones, in the order of the
declaration (declarations.records). -/
theorem Fields.Typed.names {D : Decls} : ∀ {fields : List (Name × Value)}
    {declared : List (Name × Ty)} {π : SParams}, Fields.Typed D fields declared π →
      fields.map Prod.fst = declared.map Prod.fst
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h => by rw [List.map_cons, List.map_cons, h.names]

/-- A value of an anonymous record type holds the type's fields in the alphabetical order of
their names, whatever order its literal and its type were written in. So two values of one type
hold the same names in the same order, and the structural `Eq`, `Ord` and `Show`, which take a
record's fields in the order it holds them, take them in the alphabetical order
(records.field-order). -/
theorem Decls.AnonymousRecords.value_fields {D : Decls} (h : D.AnonymousRecords) {R : Name}
    {r : RecordDecl} {args : List STy} {v : Value} (hr : D.record? R = some r)
    (ha : anonymousName R = true) (hv : Value.Typed D v (.record R args)) :
    ∃ fields, v = .record R fields ∧ fields.map Prod.fst = r.fields.map Prod.fst ∧
      (fields.map Prod.fst).Pairwise (· < ·) := by
  obtain ⟨r', fields, rfl, hr', -, hf⟩ := hv.record_inv
  cases hr.symm.trans hr'
  obtain ⟨hm, rfl⟩ := Decls.record?_name hr
  exact ⟨fields, rfl, hf.names, hf.names ▸ h.sorted r hm ha⟩

/-- What the checks of anonymous records promise: two anonymous record types of the same fields
with the same types, in any order, are one type (records.anonymous-types), and a value of one
holds its fields in the alphabetical order of their names (records.field-order). -/
structure Decls.AnonymousKept (D : Decls) : Prop where
  same : ∀ (R R' : Name) (r r' : RecordDecl), D.record? R = some r → D.record? R' = some r' →
    anonymousName R = true → anonymousName R' = true → r.fields.Perm r'.fields →
    Ty.record R [] = Ty.record R' []
  fields : ∀ (R : Name) (r : RecordDecl) (args : List STy) (v : Value), D.record? R = some r →
    anonymousName R = true → Value.Typed D v (.record R args) →
    ∃ fields, v = .record R fields ∧ fields.map Prod.fst = r.fields.map Prod.fst ∧
      (fields.map Prod.fst).Pairwise (· < ·)

theorem Decls.AnonymousRecords.kept {D : Decls} (h : D.AnonymousRecords) : D.AnonymousKept :=
  ⟨fun _ _ _ _ hr hr' ha ha' hp => h.same_type hr hr' ha ha' hp,
    fun _ _ _ _ hr ha hv => h.value_fields hr ha hv⟩

end Stilt
