import Stilt.Staging.Shapes
import Stilt.Staging.Collections
import Stilt.Anonymous
import Std.Data.String.ToInt

/-!
# Building a value through its shape

`Shape.make` is what `make` and `build` give for what the accessors read. `make_typed`: from
parts of the types that the table of meta.shapes writes, it gives a value of the type, so
`f: fn<F>(meta.Field<T, F>) -> F` and a payload of type `P` are all that a value needs.
`make_get`: from what the accessors read of a value, it gives that value back, whatever the
type, save a map's default (meta.shape-accessors), so nothing else of a value is hidden from a
derived function, a private field included (meta.private-fields).
-/

namespace Stilt.Staging

variable {D : Decls}

/-- What the accessors that build give, or none: a list of another length for an array. -/
def Shape.make : Shape → Seen → Option Value
  | .int _, .scalar v | .float _, .scalar v | .bool, .scalar v | .str, .scalar v | .unit, .scalar v => some v
  | .option _, .option (some v) => some (.variant "Option" "Some" [v])
  | .option _, .option none => some (.variant "Option" "None" [])
  | .list _, .elems vs => some (.list vs)
  | .set _, .elems vs => some (.setOf (setMake vs))
  | .map _ _, .entries es => some (.mapOf (mapMake es) none)
  | .array R _ n, .elems vs => if (vs.length : Int) = n then some (.record R [(arrayField, .list vs)]) else none
  | .tuple _, .fields fs => some (.record tupleName fs)
  | .record R _, .fields fs => some (.record R fs)
  | .variants T _, .case C vs => some (.variant T C vs)
  | _, _ => none

/-- `Option` is declared, as the prelude declares it. -/
def OptionThere (D : Decls) : Prop := ∃ t, D.variant? "Option" = some t ∧ t.typeParams = ["T"] ∧
  t.ctors.lookup "None" = some [] ∧ t.ctors.lookup "Some" = some [.param "T"]

theorem setMake_all {Q : Value → Prop} {xs : List Value} (h : ∀ x ∈ xs, Q x) : ∀ x ∈ setMake xs, Q x :=
  Keys.insertAll_all (fun _ h => by cases h) h

theorem mapMake_all {Q R : Value → Prop} {es : List (Value × Value)} (h : ∀ e ∈ es, Q e.1 ∧ R e.2) :
    ∀ e ∈ mapMake es, Q e.1 ∧ R e.2 := by
  suffices hs : ∀ (es m : List (Value × Value)), (∀ e ∈ es, Q e.1 ∧ R e.2) → (∀ e ∈ m, Q e.1 ∧ R e.2) →
      ∀ e ∈ es.foldl (fun m e => Entries.insert e.1 e.2 m) m, Q e.1 ∧ R e.2 from
    hs es [] h fun _ h => by cases h
  intro es
  induction es with
  | nil => intro m _ hm; exact hm
  | cons e es ih =>
    intro m h hm
    have he := h e (by simp)
    exact ih _ (fun e he => h e (List.mem_cons_of_mem _ he)) fun e' he' =>
      ⟨Entries.insert_keys he.1 (fun e he => (hm e he).1) e' he',
        Entries.insert_values he.2 (fun e he => (hm e he).2) e' he'⟩

theorem ctorsAt_option {t : VariantDecl} {e : Ty} (hp : t.typeParams = ["T"]) {C : Name} {σs : List Ty}
    (hC : t.ctors.lookup C = some σs) :
    (t.ctorsAt [e]).lookup C = some (σs.map (Ty.substTys [("T", e)])) := by
  rw [VariantDecl.ctorsAt, lookup_map_snd, hC]
  simp [VariantDecl.typeArgs, hp]

theorem make_record {R : Name} {args : List Ty} {r : RecordDecl} {S : Shape} {s : Seen} {v : Value}
    (hA : D.Arrays) (hr : D.record? R = some r) (hS : recordShape r args = some S)
    (hs : SeenTyped D S s) (hv : S.make s = some v) : ValueHasType D v (.record R args) := by
  obtain ⟨hm, rfl⟩ := Decls.record?_name hr
  unfold recordShape at hS
  split at hS
  · rename_i harr
    obtain ⟨hps, -, e, hfields⟩ := hA.records r hm harr
    have hat : r.fieldsAt args = [(arrayField, .list e)] := by
      simp [RecordDecl.fieldsAt, RecordDecl.typeArgs, hps, hfields]
    rw [hfields] at hS
    cases hn : arraySize? r.name with
    | none => rw [hn] at hS; cases hS
    | some n =>
      rw [hn] at hS
      cases hS
      cases hs with
      | array hvs =>
        simp only [Shape.make] at hv
        split at hv
        · cases hv
          exact .record hr (by rw [hat]; exact .cons (.list (replicate_of_all hvs)) .nil)
        · cases hv
  · cases hS
    cases hs with
    | record hf => cases hv; exact .record hr hf

theorem make_variant {T : Name} {args : List Ty} {t : VariantDecl} {s : Seen} {v : Value}
    (hO : OptionThere D) (ht : D.variant? T = some t) (hs : SeenTyped D (variantShape t args) s)
    (hv : (variantShape t args).make s = some v) : ValueHasType D v (.variant T args) := by
  have hT : t.name = T := by simpa using List.find?_some ht
  subst hT
  have hcase : ∀ {S : Shape}, S = .variants t.name (t.ctorsAt args) → SeenTyped D S s → S.make s = some v →
      ValueHasType D v (.variant t.name args) := by
    rintro _ rfl hs hv
    cases hs with
    | case hC hvs => cases hv; exact .variant ht hC hvs
  generalize hS : variantShape t args = S at hs hv
  unfold variantShape at hS
  split at hS
  · rename_i e
    split at hS
    · rename_i hname
      subst hS
      obtain ⟨t', ht', hp, hnone, hsome⟩ := hO
      rw [hname, ht'] at ht
      cases ht
      rw [hname]
      cases hs with
      | none => cases hv; exact .variant ht' (ctorsAt_option hp hnone) .nil
      | some h =>
        cases hv
        exact .variant ht' (ctorsAt_option hp hsome) (.cons (by simpa [Ty.substTys] using h) .nil)
    · exact hcase hS.symm hs hv
  · exact hcase hS.symm hs hv

/-- **What the building accessors make has the type** whose shape they are of. -/
theorem make_typed (hO : OptionThere D) (hA : D.Arrays) {τ : Ty} {S : Shape} {s : Seen} {v : Value}
    (hS : τ.shape D = some S) (hs : SeenTyped D S s) (hv : S.make s = some v) : ValueHasType D v τ := by
  cases τ with
  | int | float | bool | str | unit => cases hS; cases hs; cases hv; assumption
  | list e =>
    cases hS
    cases hs with
    | list h => cases hv; exact .list (replicate_of_all h)
  | set e =>
    cases hS
    cases hs with
    | set h => cases hv; exact .set (replicate_of_all (setMake_all h))
  | map k w =>
    cases hS
    cases hs with
    | map h =>
      cases hv
      have h' := mapMake_all (Q := (ValueHasType D · k)) (R := (ValueHasType D · w)) h
      refine .map ?_ ?_ .nil
      · simpa using replicate_of_all (vs := (mapMake _).map Prod.fst) fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact (h' e he).1
      · simpa using replicate_of_all (vs := (mapMake _).map Prod.snd) fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact (h' e he).2
  | tuple es =>
    cases hS
    cases hs with
    | tuple h => cases hv; exact .tuple h
  | record R args =>
    simp only [Ty.shape] at hS
    cases hr : D.record? R with
    | none => rw [hr] at hS; cases hS
    | some r => rw [hr] at hS; exact make_record hA hr hS hs hv
  | variant T args =>
    simp only [Ty.shape] at hS
    cases ht : D.variant? T with
    | none => rw [ht] at hS; cases hS
    | some t => rw [ht] at hS; cases hS; exact make_variant hO ht hs hv
  | _ => cases hS

/-- What the accessors read is what a set or a map of distinct keys, or an array of its size,
has: what the library makes, and the typing of values doesn't state. -/
def Seen.Whole : Shape → Seen → Prop
  | .set _, .elems ks => Distinct ks
  | .map _ _, .entries es => Distinct (es.map Prod.fst)
  | .array _ _ n, .elems vs => (vs.length : Int) = n
  | _, _ => True

theorem make_get_record {R : Name} {args : List Ty} {r : RecordDecl} {fs : List (Name × Value)}
    {S : Shape} {s : Seen} (hA : D.Arrays) (hr : D.record? R = some r)
    (hf : FieldValuesHaveTypes D fs (r.fieldsAt args)) (hS : recordShape r args = some S)
    (hs : S.get (.record R fs) = some s) (hw : s.Whole S) : S.make s = some (.record R fs) := by
  obtain ⟨hm, rfl⟩ := Decls.record?_name hr
  unfold recordShape at hS
  split at hS
  · rename_i harr
    obtain ⟨hps, -, e, hfields⟩ := hA.records r hm harr
    have hat : r.fieldsAt args = [(arrayField, .list e)] := by
      simp [RecordDecl.fieldsAt, RecordDecl.typeArgs, hps, hfields]
    rw [hat] at hf
    rw [hfields] at hS
    cases hn : arraySize? r.name with
    | none => rw [hn] at hS; cases hS
    | some n =>
      rw [hn] at hS
      cases hS
      cases hf with
      | cons hv hnil =>
        cases hnil
        cases hv with
        | list hvs => cases hs; exact ite_eq_left hw
        | closure h => cases h
        | function _ _ _ _ h => cases h
  · cases hS; cases hs; rfl

theorem make_get_variant {T C : Name} {args : List Ty} {t : VariantDecl} {vs : List Value} {s : Seen}
    (ht : D.variant? T = some t) (hs : (variantShape t args).get (.variant T C vs) = some s) :
    (variantShape t args).make s = some (.variant T C vs) := by
  have hT : t.name = T := by simpa using List.find?_some ht
  subst hT
  generalize hS : variantShape t args = S at hs ⊢
  unfold variantShape at hS
  split at hS
  · split at hS
    · rename_i hname
      subst hS
      rw [hname] at hs ⊢
      unfold Shape.get at hs
      split at hs <;> cases hs <;> simp_all [Shape.make]
    · subst hS; cases hs; rfl
  · subst hS; cases hs; rfl

/-- **`make` gives back what the accessors read** (meta.shape-accessors, meta.private-fields),
save a map's default, which is no part of its shape: so the parts that a shape gives are all
of the value. -/
theorem make_get (hA : D.Arrays) {v : Value} {τ : Ty} {S : Shape} {s : Seen}
    (hv : ValueHasType D v τ) (hS : τ.shape D = some S) (hs : S.get v = some s) (hw : s.Whole S) :
    S.make s = some v ∨ ∃ es d, v = .mapOf es d ∧ S.make s = some (.mapOf es none) := by
  cases hv with
  | int | float | str | bool | unit | list | tuple => cases hS; cases hs; exact .inl rfl
  | @record R args r fs hr hf =>
    simp only [Ty.shape, hr, Option.bind_some] at hS
    exact .inl (make_get_record hA hr hf hS hs hw)
  | variant ht hC hvs =>
    simp only [Ty.shape, ht, Option.map_some, Option.some.injEq] at hS
    subst hS
    exact .inl (make_get_variant ht hs)
  | map =>
    cases hS
    simp only [Shape.get, map?_mapOf, Option.map_some, Option.some.injEq] at hs
    subst hs
    exact .inr ⟨_, _, rfl, by rw [Shape.make, mapMake_self hw]⟩
  | set =>
    cases hS
    simp only [Shape.get, set?_setOf, Option.map_some, Option.some.injEq] at hs
    subst hs
    exact .inl (by rw [Shape.make, setMake_self hw])
  | closure h => cases h <;> cases hS
  | function _ _ _ _ h => cases h <;> cases hS

/-! ## Integers as text -/

/-- `n.text(value)`: the decimal text of an integer. -/
def intText (n : Int) : String := n.repr

/-- `n.parse(text)`: an integer of the type, written as `n.text` writes one. -/
def intParse (k : IntTy) (s : String) : Option Int :=
  s.toInt?.filter fun n => decide (k.Contains n) && intText n == s

/-- **`parse` accepts exactly what `text` writes of the type's integers** (meta.shape-accessors),
so any other text, as `"007"` or an integer out of the range, is `None`. -/
theorem intParse_iff (k : IntTy) (s : String) (n : Int) :
    intParse k s = some n ↔ k.Contains n ∧ s = intText n := by
  unfold intParse
  rw [Option.filter_eq_some_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨-, h, h'⟩; exact ⟨h, h'.symm⟩
  · rintro ⟨h, rfl⟩; exact ⟨Int.toInt?_repr n, h, rfl⟩

example : intParse .i64 "-42" = some (-42) :=
  (intParse_iff ..).2 ⟨by decide, by decide +kernel⟩

/-- `128` is no `i8`. -/
example : intParse .i8 "128" = none := by
  cases h : intParse .i8 "128" with
  | none => rfl
  | some n =>
    obtain ⟨hc, h⟩ := (intParse_iff ..).1 h
    have : n = 128 := Int.repr_injective (by rw [← intText, ← h]; decide +kernel)
    subst this
    exact absurd hc (by decide)

end Stilt.Staging
