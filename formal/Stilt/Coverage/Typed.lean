import Stilt.Soundness.Patterns
import Stilt.Coverage.Fits

/-!
# Values of the calculus's types

What the algorithm asks of values, proved of the calculus's own typing of them (`Value.Typed`).

`typedAt D s η v τ` says that `v` has the type `τ` where the type parameters in scope stand for
the types of `s` and the row variables for those of `η`, as in a call of the function that holds
the `match`. `typedAt_reads` holds at every `s`, so arms that cover every value cover them at
every instantiation, one that gives a type parameter `Never` included.

`inhabited_typed` is the converse of `Value.Typed.inhabited`: a type that
patterns.types-without-values says has values has one. So the rule neither misses a type without
values nor makes a `match` cover values that don't exist. A function type has one whatever it
returns, `fn() -> Never` included, as the rule says: a closure whose body is `loop {}`.
-/

namespace Stilt.Coverage

variable {D : Decls}

/-- `v` has the type `τ`, its type parameters replaced by `s` and its row variables read under
`η`. -/
def typedAt (D : Decls) (s : TySubst) (η : REnv) (v : Value) (τ : Ty) : Prop :=
  Value.Typed D v ((τ.substTys s).close η)

theorem all_of_valuesAt {s : TySubst} {η : REnv} : ∀ {us : List Ty} {ws : List Value},
    ValuesAt D η ws (us.map (Ty.substTys s)) → All (typedAt D s η) ws us
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    cases h with
    | cons hv h => exact .cons hv (all_of_valuesAt h)

theorem valuesAt_of_all {s : TySubst} {η : REnv} : ∀ {us : List Ty} {ws : List Value},
    All (typedAt D s η) ws us → ValuesAt D η ws (us.map (Ty.substTys s))
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    cases h with
    | cons hv h => exact .cons hv (valuesAt_of_all h)

theorem snd_tuple (ws : List Value) : (positions ws).map Prod.snd = ws := map_snd_positionsFrom 0 ws

theorem length_positions (ws : List Value) : (positions ws).length = ws.length := by
  have := congrArg List.length (snd_tuple ws)
  simpa using this

/-- The fields' types of a declared record at arguments, once the scope's type parameters are
replaced. -/
theorem fieldsAt_subst (hP : D.ParamsDeclared) {R : Name} {r : RecordDecl} (hr : D.record? R = some r)
    {args : List Ty} (hl : args.length = r.typeParams.length) (s : TySubst) :
    ((r.fieldsAt args).map Prod.snd).map (Ty.substTys s) =
      (r.fieldsAt (args.map (Ty.substTys s))).map Prod.snd := by
  rw [← RecordDecl.fieldsAt_substTys (hP.fields r (List.mem_of_find?_eq_some hr)) hl s]
  simp [Function.comp_def]

theorem ctorsAt_subst (hP : D.ParamsDeclared) {T : Name} {t : VariantDecl} (ht : D.variant? T = some t)
    {args : List Ty} (hl : args.length = t.typeParams.length) {C : Name} {us : List Ty} (s : TySubst)
    (h : (t.ctorsAt args).lookup C = some us) :
    (t.ctorsAt (args.map (Ty.substTys s))).lookup C = some (us.map (Ty.substTys s)) := by
  rw [← VariantDecl.ctorsAt_substTys (hP.payloads t (List.mem_of_find?_eq_some ht)) hl s, lookup_map_snd, h]
  rfl

/-- The values of the calculus's types are what the algorithm takes them for, at every
instantiation of the type parameters in scope. -/
theorem typedAt_reads (hD : D.WellFormed) (s : TySubst) (η : REnv) : Reads D (typedAt D s η) where
  opened := by
    intro v τ c us ws hv hc ho
    cases hc with
    | bool | unit | int | str =>
      cases v <;> simp only [Ctor.opens, reduceCtorEq] at ho <;> (try split at ho) <;>
        first | (cases ho; exact .nil) | exact nomatch ho
    | tuple =>
      rw [typedAt, Ty.substTys, Ty.close] at hv
      obtain ⟨vs, rfl, hvs⟩ := hv.tuple_inv
      simp only [Value.tuple, Ctor.opens, snd_tuple] at ho
      split at ho <;> cases ho
      have := ValuesAt.of_elems hvs
      rw [substTyList_eq_map] at this
      exact all_of_valuesAt this
    | @record R args r hr hl =>
      rw [typedAt, Ty.substTys, Ty.close, substTyList_eq_map] at hv
      obtain ⟨r', fields, rfl, hr', -, hfs⟩ := hv.record_inv
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      simp only [Ctor.opens] at ho
      split at ho <;> cases ho
      refine all_of_valuesAt ?_
      rw [fieldsAt_subst hD.paramsDeclared hr hl]
      have := (Fields.Typed.at η _ _ (hD.fieldsClosed _ (List.mem_of_find?_eq_some hr)) hfs).2
      simpa [RecordDecl.fieldsAt, RecordDecl.typeArgs, Function.comp_def] using this
    | @variant T args t C us ht hl hC =>
      rw [typedAt, Ty.substTys, Ty.close, substTyList_eq_map] at hv
      obtain ⟨t', C', τs, payload, rfl, ht', -, hC', hp⟩ := hv.variant_inv
      obtain rfl := Option.some.inj (ht.symm.trans ht')
      simp only [Ctor.opens] at ho
      split at ho <;> cases ho
      rename_i he
      subst he
      refine all_of_valuesAt ?_
      have h := ctorsAt_subst hD.paramsDeclared ht hl s hC
      rw [VariantDecl.lookup_ctorsAt, hC', Option.map_some, Option.some.injEq] at h
      rw [← h]
      exact hp.at η _ _ (hD.payloadsClosed _ (List.mem_of_find?_eq_some ht) _ (mem_of_lookup hC'))
    | @list σ n =>
      rw [typedAt, Ty.substTys, Ty.close] at hv
      obtain ⟨vs, rfl, hvs⟩ := hv.list_inv
      simp only [Ctor.opens] at ho
      split at ho <;> cases ho
      rename_i hn
      exact all_replicate.2 ⟨hn, hvs⟩
  list := by
    intro v σ hv
    rw [typedAt, Ty.substTys, Ty.close] at hv
    exact hv.list_inv
  shaped := by
    intro v τ cs hv h
    have live : ∀ {us : List Ty} {ws : List Value}, ValuesAt D η ws (us.map (Ty.substTys s)) →
        ∀ u ∈ us, Ty.Inhabited D u := by
      intro us
      induction us with
      | nil => intro _ _ u hu; exact nomatch hu
      | cons u us ih =>
        intro ws hws u' hu'
        cases hws with
        | cons hw hws =>
          rcases List.mem_cons.1 hu' with rfl | hu'
          · exact Ty.Inhabited.of_substTys hD.paramsDeclared s (hw.inhabited hD _ η rfl) _ rfl
          · exact ih hws u' hu'
    unfold typedAt at hv
    cases τ <;> simp only [ctorsOf, Option.some.injEq, reduceCtorEq] at h <;>
      simp only [Ty.substTys, Ty.close] at hv
    case bool =>
      obtain ⟨b, rfl⟩ := hv.bool_inv
      subst h
      cases b
      · exact ⟨(.bool false, []), by simp, [], by simp [Ctor.opens]⟩
      · exact ⟨(.bool true, []), by simp, [], by simp [Ctor.opens]⟩
    case unit =>
      obtain rfl := hv.unit_inv
      subst h
      exact ⟨(.unit, []), by simp, [], by simp [Ctor.opens]⟩
    case never => exact absurd (hv.inhabited hD .never η rfl) (by intro h; cases h)
    case value a => exact absurd (hv.inhabited hD (.value a) η rfl) (by intro h; cases h)
    case tuple τs =>
      obtain ⟨vs, rfl, hvs⟩ := hv.tuple_inv
      have hws := ValuesAt.of_elems hvs
      rw [substTyList_eq_map] at hws
      refine ⟨(.tuple τs.length, τs), HasCtor.tuple.listed (cs := cs) (by simp [ctorsOf, h]) (live hws), vs, ?_⟩
      have hl := hws.length
      rw [List.length_map] at hl
      simp only [Value.tuple, Ctor.opens, length_positions, hl, ↓reduceIte, snd_tuple]
    case record R args =>
      rw [substTyList_eq_map] at hv
      obtain ⟨r, fields, rfl, hr, hl, hfs⟩ := hv.record_inv
      rw [length_closeTys, List.length_map] at hl
      obtain ⟨hn, hws⟩ := Fields.Typed.at η _ _ (hD.fieldsClosed _ (List.mem_of_find?_eq_some hr)) hfs
      have hws' : ValuesAt D η (fields.map Prod.snd)
          (((r.fieldsAt args).map Prod.snd).map (Ty.substTys s)) := by
        rw [fieldsAt_subst hD.paramsDeclared hr hl]
        simpa [RecordDecl.fieldsAt, RecordDecl.typeArgs, Function.comp_def] using hws
      refine ⟨_, (HasCtor.record hr hl).listed (cs := cs) ?_ (live hws'), fields.map Prod.snd, ?_⟩
      · simpa only [ctorsOf] using h
      · simp [Ctor.opens, hn]
    case variant T args =>
      rw [substTyList_eq_map] at hv
      obtain ⟨t, C, τs, payload, rfl, ht, hl, hC, hp⟩ := hv.variant_inv
      rw [length_closeTys, List.length_map] at hl
      have hc : (t.ctorsAt args).lookup C = some (τs.map (Ty.substTys (t.typeArgs args))) := by
        rw [VariantDecl.lookup_ctorsAt, hC]; rfl
      have h' := ctorsAt_subst hD.paramsDeclared ht hl s hc
      rw [VariantDecl.lookup_ctorsAt, hC, Option.map_some, Option.some.injEq] at h'
      have hws := hp.at η _ _ (hD.payloadsClosed _ (List.mem_of_find?_eq_some ht) _ (mem_of_lookup hC))
      rw [show τs.map (Ty.substTys (t.typeParams.zip (args.map (Ty.substTys s)))) = _ from h'] at hws
      refine ⟨_, (HasCtor.variant ht hl hc).listed (cs := cs) ?_ (live hws), payload, ?_⟩
      · simpa only [ctorsOf] using h
      · simp [Ctor.opens]

/-! ## Every type said to have values has one -/

mutual

/-- Every view in a type views a string or a list, as only those are viewable
(views.what-view-is), in the parts of the type that a value of it holds. -/
def viewsOk : Ty → Bool
  | .view .str | .view (.list _) => true
  | .view _ => false
  | .list τ => viewsOk τ
  | .tuple τs | .record _ τs | .variant _ τs => viewsOkAll τs
  | _ => true

def viewsOkAll : List Ty → Bool
  | [] => true
  | τ :: τs => viewsOk τ && viewsOkAll τs

end

theorem viewsOkAll_iff : ∀ {τs : List Ty}, viewsOkAll τs = true ↔ ∀ τ ∈ τs, viewsOk τ = true
  | [] => by simp [viewsOkAll]
  | τ :: τs => by simp [viewsOkAll, viewsOkAll_iff (τs := τs)]

/-- The declared types hold no view of another type. -/
structure ViewsDeclared (D : Decls) : Prop where
  fields : ∀ r ∈ D.records, ∀ f ∈ r.fields, viewsOk f.2 = true
  payloads : ∀ t ∈ D.variants, ∀ c ∈ t.ctors, ∀ τ ∈ c.2, viewsOk τ = true

mutual

theorem viewsOk_substTys {s : TySubst} (hs : ∀ p ∈ s, viewsOk p.2 = true) :
    ∀ τ : Ty, viewsOk τ = true → viewsOk (τ.substTys s) = true
  | .param T, _ => by
    simp only [Ty.substTys]
    cases hl : s.lookup T with
    | none => rfl
    | some σ => exact hs _ (mem_of_lookup hl)
  | .list τ, h => by simp only [Ty.substTys, viewsOk] at h ⊢; exact viewsOk_substTys hs τ h
  | .tuple τs, h | .record _ τs, h | .variant _ τs, h => by
    simp only [Ty.substTys, viewsOk] at h ⊢; exact viewsOkAll_substTys hs τs h
  | .view τ, h => by cases τ <;> simp_all [Ty.substTys, viewsOk]
  | .int _, _ | .float _, _ | .bool, _ | .str, _ | .unit, _ | .never, _ | .value _, _
  | .map _ _, _ | .set _, _ | .shared _, _ | .fn _ _ _, _ => rfl

theorem viewsOkAll_substTys {s : TySubst} (hs : ∀ p ∈ s, viewsOk p.2 = true) :
    ∀ τs : List Ty, viewsOkAll τs = true → viewsOkAll (substTyList s τs) = true
  | [], _ => rfl
  | τ :: τs, h => by
    simp only [viewsOkAll, Bool.and_eq_true, substTyList] at h ⊢
    exact ⟨viewsOk_substTys hs τ h.1, viewsOkAll_substTys hs τs h.2⟩

end

/-- A type that a call may give a type parameter, with its views of strings and lists. -/
def Good (τ : Ty) : Prop := τ.Ground ∧ viewsOk τ = true

theorem Good.list {τ : Ty} (h : Good (.list τ)) : Good τ := h

theorem Good.args {τs : List Ty} {τ : Ty} (h : Good (.tuple τs)) (hτ : τ ∈ τs) : Good τ := by
  obtain ⟨⟨hc, hp, hf⟩, hv⟩ := h
  have rows : ∀ ρ ∈ τ.rows, ρ ∈ tysRows τs := by
    clear hc hp hf hv
    induction τs with
    | nil => exact nomatch hτ
    | cons σ τs ih =>
      intro ρ hρ
      rcases List.mem_cons.1 hτ with rfl | hτ
      · exact List.mem_append_left _ hρ
      · exact List.mem_append_right _ (ih hτ ρ hρ)
  have params : ∀ T ∈ τ.params, T ∈ tysParams τs := by
    clear hc hp hf hv rows
    induction τs with
    | nil => exact nomatch hτ
    | cons σ τs ih =>
      intro T hT
      rcases List.mem_cons.1 hτ with rfl | hτ
      · exact List.mem_append_left _ hT
      · exact List.mem_append_right _ (ih hτ T hT)
  refine ⟨⟨fun ρ hρ => hc ρ (rows ρ hρ), ?_, fun ρ hρ => hf ρ (rows ρ hρ)⟩, viewsOkAll_iff.1 hv τ hτ⟩
  exact List.eq_nil_iff_forall_not_mem.2 fun T hT => by
    have := params T hT
    rw [show tysParams τs = [] from hp] at this
    exact nomatch this

/-- A declared type's field at good arguments is good. -/
theorem Good.instance {τ : Ty} (hc : τ.Closed) (hf : ∀ ρ ∈ τ.rows, ρ.ParamFree)
    (hv : viewsOk τ = true) {names : List Name} (hp : ∀ T ∈ τ.params, T ∈ names) {args : List Ty}
    (hl : args.length = names.length) (ha : ∀ a ∈ args, Good a) : Good (τ.substTys (names.zip args)) := by
  have hs : ∀ p ∈ names.zip args, Good p.2 := fun p hp => ha _ (List.of_mem_zip hp).2
  refine ⟨⟨hc.substTys fun p hp => (hs p hp).1, Ty.params_substTys _ _ fun T hT => ?_, fun ρ hρ => ?_⟩,
    viewsOk_substTys (fun p hp => (hs p hp).2) τ hv⟩
  · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (List.lookup_zip_isSome (hp T hT) hl)
    exact ⟨σ, hσ, (hs _ (mem_of_lookup hσ)).1.2.1⟩
  · rcases τ.mem_rows_substTys _ hρ with hρ | ⟨p, hp, hρ⟩
    · exact hf ρ hρ
    · exact (hs p hp).1.2.2 ρ hρ

/-- The fields' types of a constructor of a good type are good. -/
theorem HasCtor.good (hD : D.WellFormed) (hV : ViewsDeclared D) {τ : Ty} {c : Ctor} {us : List Ty}
    (h : HasCtor D τ c us) (hτ : Good τ) : ∀ u ∈ us, Good u := by
  cases h with
  | bool | unit | int | str => intro u hu; exact nomatch hu
  | tuple => exact fun u hu => hτ.args hu
  | list => exact fun u hu => (List.eq_of_mem_replicate hu) ▸ hτ.list
  | @record R args r hr hl =>
    intro u hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    have hm := List.mem_of_find?_eq_some hr
    exact Good.instance (hD.fieldsClosed r hm g hg) (hD.fieldRows r hm g hg) (hV.fields r hm g hg)
      (hD.paramsDeclared.fields r hm g hg) hl fun a ha => Good.args (τs := args) hτ ha
  | @variant T args t C us ht hl hC =>
    intro u hu
    have hm := List.mem_of_find?_eq_some ht
    obtain ⟨c, hc, he⟩ := List.mem_map.1 (mem_of_lookup hC)
    cases he
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hu
    exact Good.instance (hD.payloadsClosed t hm c hc σ hσ) (hD.payloadRows t hm c hc σ hσ)
      (hV.payloads t hm c hc σ hσ) (hD.paramsDeclared.payloads t hm c hc σ hσ) hl
      fun a ha => Good.args (τs := args) hτ ha

/-- Parameters of the given modes and types, named by their positions. -/
def namedParams (ps : List (Mode × Ty)) : List Param :=
  (positions ps).map fun p => ⟨p.2.1, p.1, p.2.2, none⟩

theorem sigs_namedParams (ps : List (Mode × Ty)) : (namedParams ps).map Param.sig = ps := by
  have : (positions ps).map Prod.snd = ps := map_snd_positionsFrom 0 ps
  conv => rhs; rw [← this]
  simp [namedParams, Param.sig, Function.comp_def]

private theorem notMem_positions {α : Type} {j : Nat} : ∀ {i : Nat} {xs : List α}, j < i →
    tupleField j ∉ (positionsFrom i xs).map Prod.fst
  | _, [], _ => by simp [positionsFrom]
  | i, x :: xs, h => by
    simp only [positionsFrom, List.map_cons, List.mem_cons, not_or]
    refine ⟨fun he => ?_, notMem_positions (by omega)⟩
    have := congrArg (fun s : String => Nat.ofDigitChars 10 s.toList 0) he
    simp only [tupleField, Nat.toString_eq_repr, Nat.toList_repr,
      Nat.ofDigitChars_toDigits (b := 10) (by decide) (by decide)] at this
    omega

private theorem nodup_positions {α : Type} : ∀ (i : Nat) (xs : List α),
    ((positionsFrom i xs).map Prod.fst).Nodup
  | _, [] => by simp [positionsFrom]
  | i, x :: xs => by
    simp only [positionsFrom, List.map_cons, List.nodup_cons]
    exact ⟨notMem_positions (Nat.lt_succ_self i), nodup_positions (i + 1) xs⟩

/-- A function of any closed type: a closure whose body is `loop {}`, which ends with no value,
so it returns whatever its type says (declarations.never). -/
theorem closure_typed {ps : List (Mode × Ty)} {r : Ty} {ρ : Row} (hc : (Ty.fn ps r ρ).Closed)
    (η : REnv) : ∃ v, Value.Typed D v ((Ty.fn ps r ρ).close η) := by
  refine ⟨.closure [] ((namedParams ps).map (Param.substRows [])) r ρ ((Expr.loop .unit).substRows []),
    .closure (scope := ⟨[], fun _ _ => False, fun _ _ => False, []⟩) (Γ := []) (η := fun _ => [])
      (m := false) (τ := .never) rfl rfl ?_ ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, rfl, fun _ _ _ h => nomatch h⟩
      (.loopForever .unit (.refl _)) (.never r) .nil ?_ rfl⟩
  · have := nodup_positions 0 ps
    simpa [namedParams, Function.comp_def, positions] using this
  · rw [sigs_namedParams, hc.close η]
    exact .refl _

/-- **A type said to have values has one** (patterns.types-without-values), whatever the
environment that its row variables would be read under, for it has none. -/
theorem inhabited_typed (hD : D.WellFormed) (hV : ViewsDeclared D) (η : REnv) {σ : Ty}
    (h : Ty.Inhabited D σ) : Good σ → ∃ v, Value.Typed D v (σ.close η) := by
  have tys : ∀ {τs : List Ty}, (∀ τ ∈ τs, ∃ v, Value.Typed D v (τ.close η)) →
      ∃ vs, All (fun v τ => Value.Typed D v (τ.close η)) vs τs := by
    intro τs
    induction τs with
    | nil => exact fun _ => ⟨[], .nil⟩
    | cons τ τs ih =>
      intro h
      obtain ⟨v, hv⟩ := h τ List.mem_cons_self
      obtain ⟨vs, hvs⟩ := ih fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)
      exact ⟨v :: vs, .cons hv hvs⟩
  induction h with
  | int k => exact fun _ => ⟨.int 0, .int (by cases k <;> decide)⟩
  | float k =>
    intro _
    cases k
    · exact ⟨.float (.f32 0), .float⟩
    · exact ⟨.float (.f64 0), .float⟩
  | bool => exact fun _ => ⟨.bool true, .bool⟩
  | str => exact fun _ => ⟨.str "", .str⟩
  | unit => exact fun _ => ⟨.unit, .unit⟩
  | list τ => exact fun _ => ⟨.list [], .list (by simp)⟩
  | map κ τ => exact fun _ => ⟨.mapOf [] none, .map (by simp) (by simp) (by simp)⟩
  | set τ => exact fun _ => ⟨.setOf [], .set (by simp)⟩
  | view τ =>
    intro hg
    have := hg.2
    cases τ <;> simp only [viewsOk, Bool.false_eq_true] at this
    · exact ⟨.str "", .str⟩
    · exact ⟨.list [], .list (by simp)⟩
  | shared τ =>
    intro hg
    refine ⟨.handle τ 0, .handle ?_⟩
    rw [Ty.close, Ty.Closed.close (τ := τ) hg.1.1 η]
    exact .refl _
  | param p => exact fun hg => absurd hg.1.2.1 (by simp [Ty.params])
  | fn ps r ρ => exact fun hg => closure_typed hg.1.1 η
  | @tuple τs hin ih =>
    intro hg
    obtain ⟨vs, hvs⟩ := tys fun τ hτ => ih τ hτ (hg.args hτ)
    refine ⟨.tuple vs, .tuple ?_⟩
    clear hin ih tys hg
    induction hvs with
    | nil => exact .nil
    | cons hv _ ih => exact .cons hv ih
  | @record R args r hr hl _ ih =>
    intro hg
    have hgood := (HasCtor.record hr hl).good hD hV hg
    obtain ⟨vs, hvs⟩ := tys fun τ hτ => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hτ
      exact ih f hf (hgood _ hτ)
    refine ⟨.record R ((r.fields.map Prod.fst).zip vs), .record hr (by rw [length_closeTys, hl]) ?_⟩
    have hcl := hD.fieldsClosed r (List.mem_of_find?_eq_some hr)
    simp only [RecordDecl.fieldsAt, List.map_map] at hvs
    clear ih tys hgood hg
    generalize r.fields = fields at hvs hcl
    induction fields generalizing vs with
    | nil => cases hvs; exact .nil
    | cons f fields ih =>
      cases hvs with
      | cons hv hvs =>
        refine .cons ?_ (ih _ hvs fun g hg => hcl g (List.mem_cons_of_mem _ hg))
        rw [← (hcl f List.mem_cons_self).close_substTys]
        exact hv
  | @variant T args t c ht hl hc hin ih =>
    intro hg
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    have hlook : t.ctors.lookup c₀.1 = some c₀.2 :=
      lookup_of_mem_nodup (hD.ctorNames t (List.mem_of_find?_eq_some ht)) hc₀
    have hgood := (HasCtor.variant ht hl (by rw [VariantDecl.lookup_ctorsAt, hlook]; rfl)).good hD hV hg
    obtain ⟨vs, hvs⟩ := tys fun τ hτ => ih τ hτ (hgood τ hτ)
    refine ⟨.variant T c₀.1 vs, .variant ht (by rw [length_closeTys, hl]) hlook ?_⟩
    have hcl := hD.payloadsClosed t (List.mem_of_find?_eq_some ht) c₀ hc₀
    clear hin ih tys hgood hg hlook hc hc₀
    obtain ⟨C, us⟩ := c₀
    simp only [Prod.map] at hvs hcl ⊢
    induction us generalizing vs with
    | nil => cases hvs; exact .nil
    | cons u us ih =>
      cases hvs with
      | cons hv hvs =>
        refine .cons ?_ (ih _ hvs fun g hg => hcl g (List.mem_cons_of_mem _ hg))
        rw [← (hcl u List.mem_cons_self).close_substTys]
        exact hv

end Stilt.Coverage
