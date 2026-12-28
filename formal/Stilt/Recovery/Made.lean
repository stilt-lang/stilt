import Stilt.Recovery.Minimal

/-!
# The values that a property's cases have

`Made D τ v`: the value `v` of the type `τ` is built from scalars with tuples, lists, maps,
records and variants, as every value of a type that can be generated is. A map that a case makes
has no default. `Made.typed` says that such a value is typed in the calculus.
-/

namespace Stilt.Recovery

mutual

/-- A value of a case (tests.generable-types). -/
inductive Made (D : Decls) : Ty → Value → Prop
  | int {k n} : k.Contains n → Made D (.int k) (.int n)
  | float {k x} : x.type = k → Made D (.float k) (.float x)
  | bool {b} : Made D .bool (.bool b)
  | str {s} : Made D .str (.str s)
  | unit : Made D .unit .unit
  | tuple {τs vs} : MadeAll D τs vs → Made D (.tuple τs) (.tuple vs)
  | record {R args r vs} :
      D.record? R = some r → MadeAll D ((r.fieldsAt args).map Prod.snd) vs →
      Made D (.record R args) (.record R (((r.fieldsAt args).map Prod.fst).zip vs))
  | variant {T args t C σs vs} :
      D.variant? T = some t → (C, σs) ∈ t.ctorsAt args → MadeAll D σs vs →
      Made D (.variant T args) (.variant T C vs)
  | list {τ vs} : MadeAll D (List.replicate vs.length τ) vs → Made D (.list τ) (.list vs)
  | map {κ τ es} :
      MadeAll D (List.replicate es.length κ) (es.map Prod.fst) →
      MadeAll D (List.replicate es.length τ) (es.map Prod.snd) →
      Made D (.map κ τ) (.mapOf es none)

/-- The values of several components, in order. -/
inductive MadeAll (D : Decls) : List Ty → List Value → Prop
  | nil : MadeAll D [] []
  | cons {τ τs v vs} : Made D τ v → MadeAll D τs vs → MadeAll D (τ :: τs) (v :: vs)

end

variable {D : Decls}

theorem MadeAll.length_eq : ∀ {τs vs}, MadeAll D τs vs → τs.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length_eq

theorem madeAll_replicate {τ : Ty} : ∀ {vs : List Value},
    MadeAll D (List.replicate vs.length τ) vs ↔ ∀ v ∈ vs, Made D τ v
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => .nil⟩
  | v :: vs => by
    rw [List.length_cons, List.replicate_succ]
    constructor
    · intro h w hw
      cases h with
      | cons h hs =>
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h
        · exact madeAll_replicate.1 hs w hw
    · intro h
      exact .cons (h v List.mem_cons_self)
        (madeAll_replicate.2 fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- A list of values of one type. -/
theorem Made.list_iff {τ : Ty} {vs : List Value} :
    Made D (.list τ) (.list vs) ↔ ∀ v ∈ vs, Made D τ v :=
  ⟨fun h => by cases h with | list h => exact madeAll_replicate.1 h,
    fun h => .list (madeAll_replicate.2 h)⟩

/-- The keys and the values of entries have their types. -/
def EntriesMade (D : Decls) (κ τ : Ty) (es : List (Value × Value)) : Prop :=
  ∀ e ∈ es, Made D κ e.1 ∧ Made D τ e.2

theorem madeAll_map {τ : Ty} {f : Value × Value → Value} {es : List (Value × Value)} :
    MadeAll D (List.replicate es.length τ) (es.map f) ↔ ∀ e ∈ es, Made D τ (f e) := by
  have h := madeAll_replicate (D := D) (τ := τ) (vs := es.map f)
  rw [List.length_map] at h
  rw [h]
  exact List.forall_mem_map

theorem EntriesMade.map {κ τ : Ty} {es : List (Value × Value)} (h : EntriesMade D κ τ es) :
    Made D (.map κ τ) (.mapOf es none) :=
  .map (madeAll_map.2 fun e he => (h e he).1) (madeAll_map.2 fun e he => (h e he).2)

theorem mapOf_injective {es es' : List (Value × Value)} {d d' : Option Value}
    (h : Value.mapOf es d = .mapOf es' d') : es = es' ∧ d = d' := by
  simp only [Value.mapOf, Value.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.list.injEq,
    true_and, and_true] at h
  refine ⟨?_, ?_⟩
  · refine (List.map_inj_right fun a b hab => ?_).1 h.1
    simp only [Value.entry, Value.list.injEq, List.cons.injEq, and_true] at hab
    exact Prod.ext hab.1 hab.2
  · cases d <;> cases d' <;> simp_all

/-- The entries of a made map have their types. -/
theorem Made.entries {κ τ : Ty} {v : Value} (h : Made D (.map κ τ) v) :
    ∃ es, v = .mapOf es none ∧ EntriesMade D κ τ es := by
  cases h with
  | map hk hv => exact ⟨_, rfl, fun e he => ⟨madeAll_map.1 hk e he, madeAll_map.1 hv e he⟩⟩

mutual

/-- **A value of a case has its type in the calculus.** -/
theorem Made.typed (hD : CtorNames D) : ∀ {τ v}, Made D τ v → ValueHasType D v τ
  | _, _, .int h => .int h
  | _, _, .float h => by subst h; exact .float
  | _, _, .bool => .bool
  | _, _, .str => .str
  | _, _, .unit => .unit
  | _, _, .tuple h => .tuple (h.typed hD)
  | _, _, .record hr h => .record hr (fields_typed (h.typed hD))
  | _, _, .variant ht hc h => .variant ht (lookup_ctor hD ht hc) (h.typed hD)
  | _, _, .list h => .list (h.typed hD)
  | _, _, .map hk hv => .map (hk.typed hD) (hv.typed hD) .nil

theorem MadeAll.typed (hD : CtorNames D) : ∀ {τs vs}, MadeAll D τs vs → ValuesHaveTypes D vs τs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (h.typed hD) (hs.typed hD)

end

mutual

/-- A type's minimal value is a value of a case, as case 0 gives it (tests.property-cases). -/
theorem Minimal.made : ∀ {τ v}, Minimal D τ v → Made D τ v
  | _, _, .int => .int (IntTy.contains_zero _)
  | _, _, .float => .float (zeroFloat_type _)
  | _, _, .bool => .bool
  | _, _, .str => .str
  | _, _, .unit => .unit
  | _, _, .list => .list .nil
  | _, _, .map => EntriesMade.map fun _ h => absurd h List.not_mem_nil
  | _, _, .tuple h => .tuple h.made
  | _, _, .record hr h => .record hr h.made
  | _, _, .variant ht _ he _ _ h => .variant ht (by rw [he]; simp) h.made

theorem MinimalAll.made : ∀ {τs vs}, MinimalAll D τs vs → MadeAll D τs vs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.made hs.made

end

/-- **A type's minimal value is of the type.** -/
theorem Minimal.typed (hD : CtorNames D) {τ : Ty} {v : Value} (h : Minimal D τ v) :
    ValueHasType D v τ := h.made.typed hD

end Stilt.Recovery
