import Stilt.Coverage.Typed
import Stilt.Coverage.Witness

/-!
# Constructors build values of the calculus's types

`typedAt_makes` is the other half of `typedAt_reads`: at type arguments that have values, each
constructor builds a value of its type from any values of its fields' types, and a type that
patterns.types-without-values says has values has one. So a witness of the algorithm names values
that a program can hold.

The types covered are those that the arguments make ground: a type whose function types have an
effect row that stands for a caller's, as `fn() -> i64 ! {E}`, isn't among them.
-/

namespace Stilt.Coverage

variable {D : Decls}

/-- A type that has values keeps them when its type parameters stand for types that have some. -/
theorem inhabited_substTys (hD : D.ParamsDeclared) {s : TySubst} (hs : ∀ p ∈ s, Ty.Inhabited D p.2)
    {τ : Ty} (h : Ty.Inhabited D τ) : Ty.Inhabited D (τ.substTys s) := by
  induction h with
  | param T =>
    simp only [Ty.substTys]
    cases hl : s.lookup T with
    | none => exact .param T
    | some σ => exact hs _ (mem_of_lookup hl)
  | tuple _ ih =>
    rw [Ty.substTys, substTyList_eq_map]
    exact .tuple fun σ hσ => by
      obtain ⟨σ', h', rfl⟩ := List.mem_map.1 hσ
      exact ih σ' h'
  | @record R args r hr hl _ ih =>
    rw [Ty.substTys, substTyList_eq_map]
    refine .record hr (by simpa using hl) fun f hf => ?_
    rw [← RecordDecl.fieldsAt_substTys (hD.fields r (List.mem_of_find?_eq_some hr)) hl s] at hf
    obtain ⟨f', h', rfl⟩ := List.mem_map.1 hf
    exact ih f' h'
  | @variant T args t c ht hl hc _ ih =>
    rw [Ty.substTys, substTyList_eq_map]
    refine .variant ht (by simpa using hl) (c := (c.1, c.2.map (Ty.substTys s))) ?_ fun σ hσ => ?_
    · rw [← VariantDecl.ctorsAt_substTys (hD.payloads t (List.mem_of_find?_eq_some ht)) hl s]
      exact List.mem_map.2 ⟨c, hc, rfl⟩
    · obtain ⟨σ', h', rfl⟩ := List.mem_map.1 hσ
      exact ih σ' h'
  | _ => simp only [Ty.substTys]; constructor

theorem elems_of_valuesAt {η : REnv} : ∀ {vs : List Value} {τs : List Ty}, ValuesAt D η vs τs →
    Elems.Typed D vs (closeTys η τs)
  | _, _, .nil => .nil
  | _, _, .cons hv h => .cons hv (elems_of_valuesAt h)

theorem fields_of_valuesAt {η : REnv} {names : List Name} {args : List Ty} :
    ∀ {fields : List (Name × Ty)} {vs : List Value}, (∀ f ∈ fields, f.2.Closed) →
      ValuesAt D η vs (fields.map fun f => f.2.substTys (names.zip args)) →
      Fields.Typed D ((fields.map Prod.fst).zip vs) fields (names.zip (closeTys η args))
  | [], _, _, h => by cases h; exact .nil
  | f :: fields, _, hc, h => by
    cases h with
    | cons hv h =>
      refine .cons ?_ (fields_of_valuesAt (fun g hg => hc g (List.mem_cons_of_mem _ hg)) h)
      rw [← (hc f List.mem_cons_self).close_substTys]
      exact hv

theorem values_of_valuesAt {η : REnv} {names : List Name} {args : List Ty} :
    ∀ {τs : List Ty} {vs : List Value}, (∀ τ ∈ τs, τ.Closed) →
      ValuesAt D η vs (τs.map (Ty.substTys (names.zip args))) →
      Values.Typed D vs τs (names.zip (closeTys η args))
  | [], _, _, h => by cases h; exact .nil
  | τ :: τs, _, hc, h => by
    cases h with
    | cons hv h =>
      refine .cons ?_ (values_of_valuesAt (fun g hg => hc g (List.mem_cons_of_mem _ hg)) h)
      rw [← (hc τ List.mem_cons_self).close_substTys]
      exact hv

theorem map_fst_zip {β : Type} : ∀ {names : List Name} {vs : List β}, vs.length = names.length →
    (names.zip vs).map Prod.fst = names ∧ (names.zip vs).map Prod.snd = vs := by
  intro names vs h
  exact ⟨List.map_fst_zip (by omega), List.map_snd_zip (by omega)⟩

/-- **Constructors build typed values**, at type arguments that have values. -/
theorem typedAt_makes (hD : D.WellFormed) (hV : ViewsDeclared D) {s : TySubst}
    (hs : ∀ p ∈ s, Ty.Inhabited D p.2) (η : REnv) :
    Makes D (typedAt D s η) (fun τ => Good (τ.substTys s)) where
  int h := .int h
  str _ := .str
  some hg h := inhabited_typed hD hV η (inhabited_substTys hD.paramsDeclared hs h) hg
  good := by
    intro τ c us hg hc u hu
    have key : ∀ {c' us'}, HasCtor D (τ.substTys s) c' us' → us' = us.map (Ty.substTys s) →
        Good (u.substTys s) := fun h he => h.good hD hV hg _ (he ▸ List.mem_map_of_mem hu)
    cases hc with
    | bool | unit | int | str => exact nomatch hu
    | tuple => rw [Ty.substTys] at key; exact key .tuple (substTyList_eq_map _ _)
    | list => rw [Ty.substTys] at key; exact key .list (by rw [List.map_replicate])
    | record hr hl =>
      rw [Ty.substTys, substTyList_eq_map] at key
      exact key (.record hr (by simpa using hl)) (fieldsAt_subst hD.paramsDeclared hr hl s).symm
    | variant ht hl hC =>
      rw [Ty.substTys, substTyList_eq_map] at key
      exact key (.variant ht (by simpa using hl) (ctorsAt_subst hD.paramsDeclared ht hl s hC)) rfl
  made := by
    intro τ c us ws _ hc hws
    have hlen := hws.length
    have hat := valuesAt_of_all hws
    cases hc with
    | @bool b => cases hws; exact ⟨.bool b, .bool, by simp [Ctor.opens]⟩
    | unit => cases hws; exact ⟨.unit, .unit, rfl⟩
    | @int k n h => cases hws; exact ⟨.int n, .int h, by simp [Ctor.opens]⟩
    | @str t => cases hws; exact ⟨.str t, .str, by simp [Ctor.opens]⟩
    | tuple =>
      refine ⟨.tuple ws, ?_, by simp [Value.tuple, Ctor.opens, length_positions, hlen, snd_tuple]⟩
      rw [typedAt, Ty.substTys, Ty.close, substTyList_eq_map]
      exact .tuple (elems_of_valuesAt hat)
    | list =>
      obtain ⟨hn, hv⟩ := all_replicate.1 hws
      exact ⟨.list ws, .list hv, by simp [Ctor.opens, hn]⟩
    | @record R args r hr hl =>
      have hn : ws.length = (r.fields.map Prod.fst).length := by
        simpa [RecordDecl.fieldsAt] using hlen
      refine ⟨.record R ((r.fields.map Prod.fst).zip ws), ?_, by
        simp only [Ctor.opens, (map_fst_zip hn).1, (map_fst_zip hn).2, ↓reduceIte]⟩
      rw [typedAt, Ty.substTys, Ty.close, substTyList_eq_map]
      refine .record hr (by simpa [length_closeTys] using hl)
        (fields_of_valuesAt (hD.fieldsClosed r (List.mem_of_find?_eq_some hr)) ?_)
      rw [fieldsAt_subst hD.paramsDeclared hr hl] at hat
      simpa [RecordDecl.fieldsAt, RecordDecl.typeArgs, Function.comp_def] using hat
    | @variant T args t C us ht hl hC =>
      refine ⟨.variant T C ws, ?_, by simp [Ctor.opens]⟩
      have h := ctorsAt_subst hD.paramsDeclared ht hl s hC
      rw [VariantDecl.lookup_ctorsAt] at h
      obtain ⟨τs, hτs, he⟩ := Option.map_eq_some_iff.1 h
      rw [typedAt, Ty.substTys, Ty.close, substTyList_eq_map]
      refine .variant ht (by simpa [length_closeTys] using hl) hτs
        (values_of_valuesAt (hD.payloadsClosed t (List.mem_of_find?_eq_some ht) _ (mem_of_lookup hτs)) ?_)
      rw [← he] at hat
      exact hat

end Stilt.Coverage
