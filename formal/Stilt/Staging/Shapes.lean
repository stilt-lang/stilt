import Stilt.Theorems
import Stilt.Arrays

/-!
# The shapes of types

`Ty.shape` is the table of meta.shapes over the types of the calculus: a type's shape, or none
for a function type, `View`, `Shared` and the others of meta.types-without-shape. `Shape.get` is
what the accessors of a shape read from a value, and `Stilt.Staging.Made` has what they build.

An accessor could be asked for something that the value doesn't have. `get_typed` says that on
the values of its type none is: each gives a value of the type that the table writes beside it.
So a derived function, which knows a value through its shape alone, never goes wrong there
(meta.accessor-effects).

An `Array<E, n>` is the calculus's record of one list (`Stilt.Decls.Arrays`), whose length the
typing of its values doesn't state.
-/

namespace Stilt.Staging

/-- The cases of `meta.Shape<T>`, with the types that their accessors give. -/
inductive Shape where
  | int (k : IntTy)
  | float (k : FloatTy)
  | bool
  | str
  | unit
  | option (e : Ty)
  | list (e : Ty)
  | set (e : Ty)
  | map (k v : Ty)
  | array (name : Name) (e : Ty) (n : Int)
  | tuple (es : List Ty)
  | record (name : Name) (fields : List (Name × Ty))
  | variants (name : Name) (cases : List (Name × List Ty))

/-- The shape of a declared record: an array's when it is one. -/
def recordShape (r : RecordDecl) (args : List Ty) : Option Shape :=
  if arrayName r.name then
    match r.fields, arraySize? r.name with
    | [(_, .list e)], some n => some (.array r.name e n)
    | _, _ => none
  else some (.record r.name (r.fieldsAt args))

/-- The shape of a declared variant type: `Option`'s, or its variants. -/
def variantShape (t : VariantDecl) (args : List Ty) : Shape :=
  match args with
  | [e] => if t.name = "Option" then .option e else .variants t.name (t.ctorsAt args)
  | _ => .variants t.name (t.ctorsAt args)

/-- **The table of meta.shapes**: the first case that fits a type, or none. -/
def _root_.Stilt.Ty.shape (D : Decls) : Ty → Option Shape
  | .int k => some (.int k)
  | .float k => some (.float k)
  | .bool => some .bool
  | .str => some .str
  | .unit => some .unit
  | .list e => some (.list e)
  | .set e => some (.set e)
  | .map k v => some (.map k v)
  | .tuple es => some (.tuple es)
  | .record R args => (D.record? R).bind fun r => recordShape r args
  | .variant T args => (D.variant? T).map fun t => variantShape t args
  | .never | .param _ | .fn .. | .view _ | .shared _ | .value _ => none

/-- The types that a shape's parts have, in the order of meta.shapes. -/
def Shape.parts : Shape → List Ty
  | .int _ | .float _ | .bool | .str | .unit => []
  | .option e | .list e | .set e | .array _ e _ => [e]
  | .map k v => [k, v]
  | .tuple es => es
  | .record _ fs => fs.map Prod.snd
  | .variants _ cs => cs.flatMap Prod.snd

/-- What the accessors of a shape give for a value: the value of a scalar, the elements of a
collection in order, the entries of a map as pairs, each field's value, or the variant that the
value is with its payload. -/
inductive Seen where
  | scalar (v : Value)
  | option (o : Option Value)
  | elems (vs : List Value)
  | entries (es : List (Value × Value))
  | fields (fs : List (Name × Value))
  | case (name : Name) (payload : List Value)

/-- What the accessors read, or none where a value has nothing of the kind. -/
def Shape.get : Shape → Value → Option Seen
  | .int _, .int n => some (.scalar (.int n))
  | .float _, .float x => some (.scalar (.float x))
  | .bool, .bool b => some (.scalar (.bool b))
  | .str, .str s => some (.scalar (.str s))
  | .unit, .unit => some (.scalar .unit)
  | .option _, .variant _ "Some" [v] => some (.option (some v))
  | .option _, .variant _ "None" [] => some (.option none)
  | .list _, .list vs => some (.elems vs)
  | .set _, v => v.set?.map .elems
  | .map _ _, v => v.map?.map fun m => .entries m.1
  | .array .., .record _ [(_, .list vs)] => some (.elems vs)
  | .tuple _, .record _ fs => some (.fields fs)
  | .record _ _, .record _ fs => some (.fields fs)
  | .variants _ _, .variant _ C vs => some (.case C vs)
  | _, _ => none

/-- What the accessors give has the type that the table writes for the shape. -/
inductive SeenTyped (D : Decls) : Shape → Seen → Prop
  | int {k v} : ValueHasType D v (.int k) → SeenTyped D (.int k) (.scalar v)
  | float {k v} : ValueHasType D v (.float k) → SeenTyped D (.float k) (.scalar v)
  | bool {v} : ValueHasType D v .bool → SeenTyped D .bool (.scalar v)
  | str {v} : ValueHasType D v .str → SeenTyped D .str (.scalar v)
  | unit {v} : ValueHasType D v .unit → SeenTyped D .unit (.scalar v)
  | none {e} : SeenTyped D (.option e) (.option none)
  | some {e v} : ValueHasType D v e → SeenTyped D (.option e) (.option (some v))
  | list {e vs} : (∀ v ∈ vs, ValueHasType D v e) → SeenTyped D (.list e) (.elems vs)
  | set {e vs} : (∀ v ∈ vs, ValueHasType D v e) → SeenTyped D (.set e) (.elems vs)
  | array {R e n vs} : (∀ v ∈ vs, ValueHasType D v e) → SeenTyped D (.array R e n) (.elems vs)
  | map {k v es} : (∀ e ∈ es, ValueHasType D e.1 k ∧ ValueHasType D e.2 v) →
      SeenTyped D (.map k v) (.entries es)
  | tuple {τs vs} : ValuesHaveTypes D vs τs → SeenTyped D (.tuple τs) (.fields (positions vs))
  | record {R fs vs} : FieldValuesHaveTypes D vs fs → SeenTyped D (.record R fs) (.fields vs)
  | case {T cs C τs vs} : cs.lookup C = some τs → ValuesHaveTypes D vs τs →
      SeenTyped D (.variants T cs) (.case C vs)

variable {D : Decls}

theorem all_of_replicate {τ : Ty} : ∀ {vs : List Value}, ValuesHaveTypes D vs (List.replicate vs.length τ) →
    ∀ v ∈ vs, ValueHasType D v τ
  | [], _, _, h => by cases h
  | v :: vs, h, w, hw => by
    rw [List.length_cons, List.replicate_succ] at h
    cases h with
    | cons hv hvs =>
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hv
      · exact all_of_replicate hvs w hw

theorem replicate_of_all {τ : Ty} : ∀ {vs : List Value}, (∀ v ∈ vs, ValueHasType D v τ) →
    ValuesHaveTypes D vs (List.replicate vs.length τ)
  | [], _ => .nil
  | v :: vs, h => .cons (h v (by simp)) (replicate_of_all fun v hv => h v (List.mem_cons_of_mem _ hv))

@[simp] theorem set?_setOf (ks : List Value) : (Value.setOf ks).set? = some ks := by
  simp [Value.setOf, Value.set?, Value.listField?, Value.list?]

theorem mapM_entry : ∀ es : List (Value × Value), es.mapM (Value.entry? ∘ Value.entry) = some es
  | [] => rfl
  | (k, v) :: es => by simp [List.mapM_cons, Value.entry, Value.entry?, mapM_entry es]

@[simp] theorem map?_mapOf (es : List (Value × Value)) (d : Option Value) :
    (Value.mapOf es d).map? = some (es, d) := by
  have h : (defaultField == entriesField) = false := by decide
  cases d <;>
    simp [Value.mapOf, Value.map?, Value.listField?, Value.list?, List.lookup_cons, h, List.mapM_map,
      mapM_entry]

/-- The declaration of `Option` is the prelude's, where the program has one. -/
def OptionDeclared (D : Decls) : Prop := ∀ t, D.variant? "Option" = some t →
  t.typeParams = ["T"] ∧ ∀ C τs, t.ctors.lookup C = some τs →
    (C = "None" ∧ τs = []) ∨ (C = "Some" ∧ τs = [.param "T"])

theorem get_record {R : Name} {args : List Ty} {r : RecordDecl} {fs : List (Name × Value)} {S : Shape}
    (hA : D.Arrays) (hr : D.record? R = some r) (hf : FieldValuesHaveTypes D fs (r.fieldsAt args))
    (hS : recordShape r args = some S) : ∃ s, S.get (.record R fs) = some s ∧ SeenTyped D S s := by
  unfold recordShape at hS
  split at hS
  · rename_i harr
    obtain ⟨hps, -, e, hfields⟩ := hA.records r (List.mem_of_find?_eq_some hr) harr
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
        | list hvs => exact ⟨_, rfl, .array (all_of_replicate hvs)⟩
        | closure h => cases h
        | function _ _ _ _ h => cases h
  · cases hS; exact ⟨_, rfl, .record hf⟩

theorem get_variant {T C : Name} {args : List Ty} {t : VariantDecl} {vs : List Value} {τs : List Ty}
    {S : Shape} (hO : OptionDeclared D) (ht : D.variant? T = some t)
    (hC : (t.ctorsAt args).lookup C = some τs) (hvs : ValuesHaveTypes D vs τs)
    (hS : (Ty.variant T args).shape D = some S) :
    ∃ s, S.get (.variant T C vs) = some s ∧ SeenTyped D S s := by
  simp only [Ty.shape, ht, Option.map_some, Option.some.injEq] at hS
  subst hS
  unfold variantShape
  split
  · rename_i e
    split
    · rename_i hname
      have hT : t.name = T := by simpa using List.find?_some ht
      obtain ⟨hps, hcs⟩ := hO t (by rw [← hname, hT]; exact ht)
      unfold VariantDecl.ctorsAt at hC
      rw [lookup_map_snd] at hC
      cases hl : t.ctors.lookup C with
      | none => rw [hl] at hC; cases hC
      | some σs =>
        rw [hl] at hC
        cases hC
        rcases hcs C σs hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hvs; exact ⟨_, rfl, .none⟩
        · have he : (Ty.param "T").substTys (t.typeArgs [e]) = e := by
            simp [VariantDecl.typeArgs, hps, Ty.substTys]
          simp only [List.map_cons, List.map_nil, he] at hvs
          cases hvs with
          | cons hv hnil => cases hnil; exact ⟨_, rfl, .some hv⟩
    · exact ⟨_, rfl, .case hC hvs⟩
  · exact ⟨_, rfl, .case hC hvs⟩

/-- **The accessors of a shape read every value of its type**, and give each part at the type
that the table of meta.shapes writes. -/
theorem get_typed (hO : OptionDeclared D) (hA : D.Arrays) {v : Value} {τ : Ty} {S : Shape}
    (hv : ValueHasType D v τ) (hS : τ.shape D = some S) : ∃ s, S.get v = some s ∧ SeenTyped D S s := by
  cases hv with
  | int h => cases hS; exact ⟨_, rfl, .int (.int h)⟩
  | float => cases hS; exact ⟨_, rfl, .float .float⟩
  | str => cases hS; exact ⟨_, rfl, .str .str⟩
  | bool => cases hS; exact ⟨_, rfl, .bool .bool⟩
  | unit => cases hS; exact ⟨_, rfl, .unit .unit⟩
  | @record R args r fs hr hf =>
    simp only [Ty.shape, hr, Option.bind_some] at hS
    exact get_record hA hr hf hS
  | variant ht hC hvs => exact get_variant hO ht hC hvs hS
  | list h => cases hS; exact ⟨_, rfl, .list (all_of_replicate h)⟩
  | tuple h => cases hS; exact ⟨_, rfl, .tuple h⟩
  | map hk hv hd =>
    cases hS
    refine ⟨_, by simp only [Shape.get, map?_mapOf]; rfl, .map fun e he => ⟨?_, ?_⟩⟩
    · exact all_of_replicate (by simpa using hk) _ (List.mem_map_of_mem he)
    · exact all_of_replicate (by simpa using hv) _ (List.mem_map_of_mem he)
  | set h => cases hS; exact ⟨_, by simp only [Shape.get, set?_setOf]; rfl, .set (all_of_replicate h)⟩
  | closure h => cases h <;> cases hS
  | function _ _ _ _ h => cases h <;> cases hS

end Stilt.Staging
