import Stilt.Declarations.Groups
import Stilt.Inhabited

/-!
# Records that contain themselves

A record must not contain itself through record fields and tuple elements alone
(declarations.recursive-types). `PartOf` is that containment on types, each record's fields at its
type arguments. `Decls.held` finds, for each record type, the records and the type parameters that
its fields hold, as a least set, and `holds_iff` proves that it finds what `PartOf` says, though a
record type has instances without end. `Decls.selfHolding` is then the errors, one for each group
of records that contain one another, at the last of their declarations, and `selfHolding_empty`
gives the reason for the rule: no value of such a record can be built.
-/

namespace Stilt

/-- `PartOf D σ τ`: a value of type `τ` contains one of type `σ` through record fields and tuple
elements alone, or is one. A variant type, a collection, a function type and a `Shared` hold
nothing this way (declarations.recursive-types). -/
inductive PartOf (D : Decls) (σ : Ty) : Ty → Prop
  | self : PartOf D σ σ
  | element {τs : List Ty} {τ : Ty} : τ ∈ τs → PartOf D σ τ → PartOf D σ (.tuple τs)
  | field {R : Name} {args : List Ty} {r : RecordDecl} {f : Name × Ty} : D.record? R = some r →
      args.length = r.typeParams.length → f ∈ r.fieldsAt args → PartOf D σ f.2 → PartOf D σ (.record R args)

/-- The record type `R` contains the record type `S`, at some type arguments, through its fields
as they are declared. -/
def Decls.Contains (D : Decls) (R S : Name) : Prop :=
  ∃ r, D.record? R = some r ∧ ∃ f ∈ r.fields, ∃ s args, D.record? S = some s ∧
    args.length = s.typeParams.length ∧ PartOf D (.record S args) f.2

/-! ## What a type holds, by names -/

/-- What a value holds: a record of some type arguments, or a value of a type parameter's type. -/
inductive Holding where
  | record (R : Name)
  | param (T : Name)
  deriving DecidableEq, Repr

/-- `Holds D h τ`: `τ` holds `h`, where a record holds what its declared fields do, and through a
type parameter that its fields hold, what the argument for it does. -/
inductive Holds (D : Decls) : Holding → Ty → Prop
  | param {T : Name} : Holds D (.param T) (.param T)
  | element {h : Holding} {τs : List Ty} {τ : Ty} : τ ∈ τs → Holds D h τ → Holds D h (.tuple τs)
  | record {R : Name} {args : List Ty} {r : RecordDecl} : D.record? R = some r →
      args.length = r.typeParams.length → Holds D (.record R) (.record R args)
  | inside {R S : Name} {args : List Ty} {r : RecordDecl} {f : Name × Ty} : D.record? R = some r →
      args.length = r.typeParams.length → f ∈ r.fields → Holds D (.record S) f.2 →
      Holds D (.record S) (.record R args)
  | argument {h : Holding} {R P : Name} {args : List Ty} {r : RecordDecl} {f : Name × Ty} {σ : Ty} :
      D.record? R = some r → args.length = r.typeParams.length → f ∈ r.fields → Holds D (.param P) f.2 →
      (r.typeArgs args).lookup P = some σ → Holds D h σ → Holds D h (.record R args)

variable {D : Decls}

theorem PartOf.trans {σ τ υ : Ty} (h : PartOf D τ υ) (h' : PartOf D σ τ) : PartOf D σ υ := by
  induction h with
  | self => exact h'
  | element hm _ ih => exact .element hm ih
  | field hR hl hf _ ih => exact .field hR hl hf ih

theorem mem_params_of_mem {T : Name} : ∀ {τs : List Ty} {τ : Ty}, τ ∈ τs → T ∈ τ.params → T ∈ tysParams τs
  | υ :: τs, τ, hm, h => by
    rw [tysParams]
    rcases List.mem_cons.1 hm with rfl | hm
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (mem_params_of_mem hm h)

/-- A type parameter that a type holds is one that it names. -/
theorem Holds.named {h : Holding} {τ : Ty} (hh : Holds D h τ) : ∀ P, h = .param P → P ∈ τ.params := by
  induction hh with
  | param => intro P e; cases e; simp [Ty.params]
  | element hm _ ih => exact fun P e => mem_params_of_mem hm (ih P e)
  | record => intro P e; cases e
  | inside => intro P e; cases e
  | argument _ _ _ _ hσ _ _ ih => exact fun P e => mem_params_of_mem (List.mem_of_lookup_zip hσ) (ih P e)

theorem lookup_typeArgs_map {r : RecordDecl} {args : List Ty} {P : Name} (s : TySubst) :
    (r.typeArgs (args.map (Ty.substTys s))).lookup P = ((r.typeArgs args).lookup P).map (Ty.substTys s) := by
  rw [RecordDecl.typeArgs, List.zip_map_right, RecordDecl.typeArgs]
  exact lookup_map_snd _ _ _

/-- What holds a record contains it at any instance, and what holds a type parameter contains what
the instance gives it. -/
theorem Holds.partOf {h : Holding} {τ : Ty} (hh : Holds D h τ) : ∀ s : TySubst,
    (∀ S, h = .record S → ∃ d args, D.record? S = some d ∧ args.length = d.typeParams.length ∧
      PartOf D (.record S args) (τ.substTys s)) ∧
    ∀ P, h = .param P → PartOf D ((Ty.param P).substTys s) (τ.substTys s) := by
  induction hh with
  | param => exact fun s => ⟨fun _ h => (nomatch h), fun _ h => by cases h; exact .self⟩
  | element hm _ ih =>
    intro s
    rw [Ty.substTys, substTyList_eq_map]
    exact ⟨fun S e => let ⟨d, args, hd, hl, h⟩ := (ih s).1 S e
      ⟨d, args, hd, hl, .element (List.mem_map_of_mem hm) h⟩,
      fun P e => .element (List.mem_map_of_mem hm) ((ih s).2 P e)⟩
  | record hR hl =>
    intro s
    rw [Ty.substTys, substTyList_eq_map]
    exact ⟨fun _ h => by cases h; exact ⟨_, _, hR, by simpa using hl, .self⟩, fun _ h => by cases h⟩
  | @inside R S args r f hR hl hf _ ih =>
    intro s
    refine ⟨fun S' e => ?_, fun _ h => nomatch h⟩
    obtain ⟨d, as, hd, hla, h⟩ := (ih (r.typeArgs (args.map (Ty.substTys s)))).1 S' e
    rw [Ty.substTys, substTyList_eq_map]
    exact ⟨d, as, hd, hla, .field hR (by simpa using hl) (List.mem_map_of_mem hf) h⟩
  | @argument h R P args r f σ hR hl hf _ hσ _ ihf ihσ =>
    intro s
    have h := (ihf (r.typeArgs (args.map (Ty.substTys s)))).2 P rfl
    rw [Ty.substTys, lookup_typeArgs_map, hσ, Option.map_some, Option.getD_some] at h
    rw [Ty.substTys, substTyList_eq_map]
    have step : ∀ υ, PartOf D υ (σ.substTys s) → PartOf D υ (.record R (args.map (Ty.substTys s))) := fun υ hυ =>
      .field hR (by simpa using hl) (List.mem_map_of_mem hf) (h.trans hυ)
    exact ⟨fun S e => let ⟨d, as, hd, hla, h⟩ := (ihσ s).1 S e; ⟨d, as, hd, hla, step _ h⟩,
      fun Q e => step _ ((ihσ s).2 Q e)⟩

/-- What an instance holds, the type holds, or a type parameter that it holds is given what
does. -/
theorem Holds.of_substTys {h : Holding} {τ' : Ty} (hh : Holds D h τ') : ∀ {τ : Ty} {s : TySubst},
    τ.substTys s = τ' → (∃ S, h = .record S ∧ Holds D h τ) ∨
      ∃ P, Holds D (.param P) τ ∧ Holds D h ((Ty.param P).substTys s) := by
  have whole : ∀ {h : Holding} {P : Name} {s : TySubst} {τ' : Ty}, Holds D h τ' → (Ty.param P).substTys s = τ' →
      ∃ Q, Holds D (.param Q) (.param P) ∧ Holds D h ((Ty.param Q).substTys s) := fun h e =>
    ⟨_, .param, e ▸ h⟩
  induction hh with
  | param =>
    intro τ s hτ
    cases τ <;> simp only [Ty.substTys, reduceCtorEq] at hτ
    exact .inr (whole .param hτ)
  | element hm hh ih =>
    intro τ s hτ
    cases τ <;> simp only [Ty.substTys, reduceCtorEq] at hτ
    case param => exact .inr (whole (.element hm hh) hτ)
    case tuple =>
      rw [Ty.tuple.injEq, substTyList_eq_map] at hτ
      subst hτ
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hm
      rcases ih rfl with ⟨S, e, h⟩ | ⟨P, hP, h⟩
      · exact .inl ⟨S, e, .element hυ h⟩
      · exact .inr ⟨P, .element hυ hP, h⟩
  | record hR hl =>
    intro τ s hτ
    cases τ <;> simp only [Ty.substTys, reduceCtorEq] at hτ
    case param => exact .inr (whole (.record hR hl) hτ)
    case record =>
      obtain ⟨rfl, hargs⟩ := Ty.record.inj hτ
      rw [substTyList_eq_map] at hargs
      subst hargs
      exact .inl ⟨_, rfl, .record hR (by simpa using hl)⟩
  | inside hR hl hf hh _ =>
    intro τ s hτ
    cases τ <;> simp only [Ty.substTys, reduceCtorEq] at hτ
    case param => exact .inr (whole (.inside hR hl hf hh) hτ)
    case record =>
      obtain ⟨rfl, hargs⟩ := Ty.record.inj hτ
      rw [substTyList_eq_map] at hargs
      subst hargs
      exact .inl ⟨_, rfl, .inside hR (by simpa using hl) hf hh⟩
  | argument hR hl hf hP hσ hh _ ih =>
    intro τ s hτ
    cases τ <;> simp only [Ty.substTys, reduceCtorEq] at hτ
    case param => exact .inr (whole (.argument hR hl hf hP hσ hh) hτ)
    case record =>
      obtain ⟨rfl, hargs⟩ := Ty.record.inj hτ
      rw [substTyList_eq_map] at hargs
      subst hargs
      rw [lookup_typeArgs_map] at hσ
      obtain ⟨σ', hσ', rfl⟩ := Option.map_eq_some_iff.1 hσ
      rcases ih rfl with ⟨S, e, h⟩ | ⟨Q, hQ, h⟩
      · exact .inl ⟨S, e, .argument hR (by simpa using hl) hf hP hσ' h⟩
      · exact .inr ⟨Q, .argument hR (by simpa using hl) hf hP hσ' hQ, h⟩

/-- What a part holds, the whole holds. -/
theorem Holds.of_partOf {h : Holding} {σ τ : Ty} (hp : PartOf D σ τ) (hD : D.ParamsDeclared)
    (hh : Holds D h σ) : Holds D h τ := by
  induction hp with
  | self => exact hh
  | element hm _ ih => exact .element hm ih
  | @field R args r f hR hl hf _ ih =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    rcases ih.of_substTys (τ := g.2) rfl with ⟨S, e, h⟩ | ⟨P, hP, h⟩
    · subst e; exact .inside hR hl hg h
    · have := List.lookup_zip_isSome (bs := args)
        (hD.fields r (List.mem_of_find?_eq_some hR) g hg P (hP.named P rfl)) hl
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 this
      rw [Ty.substTys, RecordDecl.typeArgs, hσ] at h
      exact .argument hR hl hg hP hσ h

/-- **What a record type contains is found by names alone**: it contains another, at some type
arguments, exactly when one of its declared fields holds it. -/
theorem contains_iff (hD : D.ParamsDeclared) {R S : Name} : D.Contains R S ↔
    ∃ r, D.record? R = some r ∧ ∃ f ∈ r.fields, Holds D (.record S) f.2 := by
  constructor
  · rintro ⟨r, hR, f, hf, s, args, hS, hl, hp⟩
    exact ⟨r, hR, f, hf, .of_partOf hp hD (.record hS hl)⟩
  · rintro ⟨r, hR, f, hf, h⟩
    obtain ⟨s, args, hS, hl, hp⟩ := (h.partOf []).1 S rfl
    exact ⟨r, hR, f, hf, s, args, hS, hl, by rwa [Ty.substTys_nil] at hp⟩

/-- Containment passes on. -/
theorem Decls.Contains.trans (hD : D.ParamsDeclared) {R S T : Name} (h : D.Contains R S) (h' : D.Contains S T) :
    D.Contains R T := by
  obtain ⟨r, hR, f, hf, s, args, hS, hl, hp⟩ := h
  obtain ⟨s', hS', g, hg, hT⟩ := (contains_iff hD).1 h'
  obtain rfl := Option.some.inj (hS.symm.trans hS')
  exact (contains_iff hD).2 ⟨r, hR, f, hf, .of_partOf hp hD (.inside hS hl hg hT)⟩

/-- **No value of a record that contains itself can be built** (declarations.recursive-types): its
type has no values at any type arguments, as `Never` has none. -/
theorem Decls.Contains.empty (hD : D.ParamsDeclared) {R : Name} (h : D.Contains R R) (args : List Ty) :
    ¬ Ty.Inhabited D (.record R args) := by
  obtain ⟨r, hR, f, hf, hh⟩ := (contains_iff hD).1 h
  have none : ∀ {τ : Ty}, Ty.Inhabited D τ → ∀ bs, ¬ PartOf D (.record R bs) τ := by
    intro τ hτ
    induction hτ with
    | tuple _ ih => intro bs hp; cases hp with | element hm hp => exact ih _ hm _ hp
    | @record R' args' _ hR' hl _ ih =>
      intro bs hp
      cases hp with
      | self =>
        obtain rfl := Option.some.inj (hR.symm.trans hR')
        obtain ⟨_, as', _, _, hp⟩ := (hh.partOf (r.typeArgs args')).1 R rfl
        exact ih _ (List.mem_map_of_mem hf) as' hp
      | field hR'' _ hf' hp =>
        obtain rfl := Option.some.inj (hR'.symm.trans hR'')
        exact ih _ hf' bs hp
    | _ => intro bs hp; cases hp
  exact fun hi => none hi args .self

/-! ## Finding them -/

mutual

/-- Whether a type holds `h`, where `known` says what the record types hold. -/
def Ty.holdsBy (D : Decls) (known : List (Name × Holding)) (h : Holding) : Ty → Bool
  | .param T => decide (h = .param T)
  | .tuple τs => tysHoldBy D known h τs
  | .record R args =>
    match D.record? R with
    | some r => decide (args.length = r.typeParams.length) &&
        (decide (h = .record R) || (match h with | .record _ => decide ((R, h) ∈ known) | .param _ => false) ||
          argsHoldBy D known h R [] r.typeParams args)
    | none => false
  | _ => false

def tysHoldBy (D : Decls) (known : List (Name × Holding)) (h : Holding) : List Ty → Bool
  | [] => false
  | τ :: τs => τ.holdsBy D known h || tysHoldBy D known h τs

/-- Whether the argument for a type parameter that `R` holds does; `seen` are the parameters
before. -/
def argsHoldBy (D : Decls) (known : List (Name × Holding)) (h : Holding) (R : Name) (seen : List Name) :
    List Name → List Ty → Bool
  | P :: Ps, σ :: σs =>
    (decide (P ∉ seen) && decide ((R, .param P) ∈ known) && σ.holdsBy D known h) ||
      argsHoldBy D known h R (P :: seen) Ps σs
  | _, _ => false

end

/-- What a record type may hold: the records of the program, and what its fields name. -/
def Decls.holdings (D : Decls) : List (Name × Holding) :=
  D.records.flatMap fun r => (D.records.map fun s => (r.name, .record s.name)) ++
    r.fields.flatMap fun f => f.2.params.map fun P => (r.name, .param P)

/-- What each record type holds through its fields, found by rounds. -/
def Decls.held (D : Decls) : List (Name × Holding) :=
  leastFacts D.holdings fun known x => match D.record? x.1 with
    | some r => r.fields.any fun f => f.2.holdsBy D known x.2
    | none => false

/-- Whether the record type `R` contains the record type `S`. -/
def Decls.containsRecord (D : Decls) (R S : Name) : Bool := decide ((R, .record S) ∈ D.held)

/-- **The records that contain themselves** (E0309, declarations.recursive-types): one error for
each group of records that contain one another through fields and tuple elements alone, at the
last of their declarations. -/
def Decls.selfHolding (D : Decls) : List Name :=
  lastOfGroups D.containsRecord (D.records.map RecordDecl.name)

/-- What is so of a record type and what it holds. -/
def Decls.HoldsInside (D : Decls) (x : Name × Holding) : Prop :=
  ∃ r, D.record? x.1 = some r ∧ ∃ f ∈ r.fields, Holds D x.2 f.2

mutual

theorem holdsBy_sound {known : List (Name × Holding)} (hk : ∀ x ∈ known, D.HoldsInside x) {h : Holding} :
    ∀ {τ : Ty}, τ.holdsBy D known h = true → Holds D h τ
  | .param T, hh => by obtain rfl := of_decide_eq_true hh; exact .param
  | .tuple τs, hh => let ⟨_, hm, h⟩ := tysHoldBy_sound hk hh; .element hm h
  | .record R args, hh => by
    unfold Ty.holdsBy at hh
    split at hh
    · rename_i r hR
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh
      obtain ⟨hl, (hh | hh) | hh⟩ := hh
      · subst hh; exact .record hR hl
      · split at hh
        · obtain ⟨r', hR', f, hf, hh⟩ := hk _ (of_decide_eq_true hh)
          obtain rfl := Option.some.inj (hR.symm.trans hR')
          exact .inside hR hl hf hh
        · cases hh
      · obtain ⟨P, σ, -, hσ, hP, hh⟩ := argsHoldBy_sound hk hh
        obtain ⟨r', hR', f, hf, hP⟩ := hk _ hP
        obtain rfl := Option.some.inj (hR.symm.trans hR')
        exact .argument hR hl hf hP hσ hh
    · cases hh
  | .int _, hh | .float _, hh | .bool, hh | .str, hh | .unit, hh | .never, hh | .list _, hh | .map _ _, hh
  | .set _, hh | .view _, hh | .shared _, hh | .fn .., hh | .variant _ _, hh | .value _, hh => by
    simp [Ty.holdsBy] at hh

theorem tysHoldBy_sound {known : List (Name × Holding)} (hk : ∀ x ∈ known, D.HoldsInside x) {h : Holding} :
    ∀ {τs : List Ty}, tysHoldBy D known h τs = true → ∃ τ ∈ τs, Holds D h τ
  | [], hh => by simp [tysHoldBy] at hh
  | τ :: τs, hh => by
    rw [tysHoldBy, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨τ, .head _, holdsBy_sound hk hh⟩
    · obtain ⟨υ, hm, h⟩ := tysHoldBy_sound hk hh; exact ⟨υ, .tail _ hm, h⟩

theorem argsHoldBy_sound {known : List (Name × Holding)} (hk : ∀ x ∈ known, D.HoldsInside x) {h : Holding}
    {R : Name} : ∀ {seen Ps : List Name} {σs : List Ty}, argsHoldBy D known h R seen Ps σs = true →
      ∃ P σ, P ∉ seen ∧ (Ps.zip σs).lookup P = some σ ∧ (R, .param P) ∈ known ∧ Holds D h σ
  | _, [], _, hh | _, _ :: _, [], hh => by simp [argsHoldBy] at hh
  | seen, P :: Ps, σ :: σs, hh => by
    simp only [argsHoldBy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
    rcases hh with ⟨⟨hs, hP⟩, hh⟩ | hh
    · exact ⟨P, σ, hs, by simp, hP, holdsBy_sound hk hh⟩
    · obtain ⟨Q, υ, hQ, hl, hk', h⟩ := argsHoldBy_sound hk hh
      rw [List.mem_cons, not_or] at hQ
      exact ⟨Q, υ, hQ.2, by rw [List.zip_cons_cons, List.lookup_cons, beq_false_of_ne hQ.1]; exact hl, hk', h⟩

end

theorem tysHoldBy_of {known : List (Name × Holding)} {h : Holding} {τ : Ty} : ∀ {τs : List Ty}, τ ∈ τs →
    τ.holdsBy D known h = true → tysHoldBy D known h τs = true
  | υ :: τs, hm, hh => by
    rw [tysHoldBy, Bool.or_eq_true]
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inl hh
    · exact .inr (tysHoldBy_of hm hh)

theorem argsHoldBy_of {known : List (Name × Holding)} {h : Holding} {R P : Name} {σ : Ty}
    (hP : (R, .param P) ∈ known) (hh : σ.holdsBy D known h = true) : ∀ {seen Ps : List Name} {σs : List Ty},
      P ∉ seen → (Ps.zip σs).lookup P = some σ → argsHoldBy D known h R seen Ps σs = true
  | _, [], _, _, hl | _, _ :: _, [], _, hl => by simp at hl
  | seen, Q :: Ps, υ :: σs, hs, hl => by
    simp only [argsHoldBy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [List.zip_cons_cons, List.lookup_cons] at hl
    split at hl
    · rename_i e
      obtain rfl := beq_iff_eq.1 e
      cases hl
      exact .inl ⟨⟨hs, hP⟩, hh⟩
    · rename_i e
      exact .inr (argsHoldBy_of hP hh (by simpa [hs] using e) hl)

/-- What a type holds, the search says it does, once what the record types hold is all known. -/
theorem holdsBy_complete {known : List (Name × Holding)}
    (hk : ∀ R r h, D.record? R = some r → ∀ f ∈ r.fields, Holds D h f.2 → f.2.holdsBy D known h = true →
      (R, h) ∈ known) {h : Holding} {τ : Ty} (hh : Holds D h τ) : τ.holdsBy D known h = true := by
  induction hh with
  | param => simp [Ty.holdsBy]
  | element hm _ ih => exact tysHoldBy_of hm ih
  | record hR hl => simp [Ty.holdsBy, hR, hl]
  | inside hR hl hf hh ih => simp [Ty.holdsBy, hR, hl, hk _ _ _ hR _ hf hh ih]
  | argument hR hl hf hP hσ _ ihP ih =>
    simp only [Ty.holdsBy, hR, hl, decide_true, Bool.true_and, Bool.or_eq_true]
    exact .inr (argsHoldBy_of (hk _ _ _ hR _ hf hP ihP) ih (by simp) hσ)

/-- **What the search finds is what the fields hold**. -/
theorem mem_held {R : Name} {h : Holding} : (R, h) ∈ D.held ↔ D.HoldsInside (R, h) := by
  constructor
  · refine leastFacts_sound (P := D.HoldsInside) (fun known hk x hx => ?_) (R, h)
    split at hx
    · rename_i r hR
      obtain ⟨f, hf, hh⟩ := List.any_eq_true.1 hx
      exact ⟨r, hR, f, hf, holdsBy_sound hk hh⟩
    · cases hx
  · have closed : ∀ R r h, D.record? R = some r → ∀ f ∈ r.fields, Holds D h f.2 →
        f.2.holdsBy D D.held h = true → (R, h) ∈ D.held := by
      intro R r h hR f hf hh hb
      refine leastFacts_closed ?_ ?_
      · have hr := List.mem_of_find?_eq_some hR
        have hn := List.find?_some hR
        rw [beq_iff_eq] at hn
        refine List.mem_flatMap.2 ⟨r, hr, List.mem_append.2 ?_⟩
        cases h with
        | record S =>
          obtain ⟨s, _, hS, _⟩ := (hh.partOf []).1 S rfl
          have hsn := List.find?_some hS
          rw [beq_iff_eq] at hsn
          exact .inl (List.mem_map.2 ⟨s, List.mem_of_find?_eq_some hS, by rw [hn, hsn]⟩)
        | param P =>
          exact .inr (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨P, hh.named P rfl, by rw [hn]⟩⟩)
      · simp only [hR]
        exact List.any_eq_true.2 ⟨f, hf, hb⟩
    rintro ⟨r, hR, f, hf, hh⟩
    exact closed R r h hR f hf hh (holdsBy_complete closed hh)

/-- The search decides containment. -/
theorem containsRecord_iff (hD : D.ParamsDeclared) {R S : Name} : D.containsRecord R S = true ↔ D.Contains R S := by
  rw [Decls.containsRecord, decide_eq_true_eq, mem_held, contains_iff hD]; rfl

/-- **E0309** (declarations.recursive-types): a program has none exactly when no record type
contains itself through record fields and tuple elements alone, at any type arguments. -/
theorem selfHolding_nil (hD : D.ParamsDeclared) :
    D.selfHolding = [] ↔ ∀ r ∈ D.records, ¬ D.Contains r.name r.name := by
  rw [Decls.selfHolding, lastOfGroups_nil (leads := D.containsRecord) fun R S T h h' =>
    (containsRecord_iff hD).2 (((containsRecord_iff hD).1 h).trans hD ((containsRecord_iff hD).1 h'))]
  simp only [List.forall_mem_map, ← containsRecord_iff hD, Bool.not_eq_true]

/-- **Each group of records that contain one another is one error** (declarations.recursive-types):
a record that contains itself has exactly one error in its group. That error is at the last
declaration of the group (`lastOfGroups_last`). -/
theorem selfHolding_group (hD : D.ParamsDeclared) {r : RecordDecl} (hr : r ∈ D.records)
    (hc : D.Contains r.name r.name) : ∃ S ∈ D.selfHolding, (D.Contains r.name S ∧ D.Contains S r.name) ∧
      ∀ S' ∈ D.selfHolding, D.Contains r.name S' → D.Contains S' r.name → S' = S := by
  have := group_reported (leads := D.containsRecord) (fun R S T h h' =>
    (containsRecord_iff hD).2 (((containsRecord_iff hD).1 h).trans hD ((containsRecord_iff hD).1 h')))
    (List.mem_map_of_mem (f := RecordDecl.name) hr) ((containsRecord_iff hD).2 hc)
  unfold Decls.selfHolding
  simpa only [containsRecord_iff hD] using this

end Stilt
