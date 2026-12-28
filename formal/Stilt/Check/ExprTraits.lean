import Stilt.Check.ExprTypes

/-!
# Decisions on traits

That a type is a key type (`Decls.Key`, std.map-key-bounds), that it implements a trait of the
prelude (`Decls.Implements`, traits.structural-impls) or meets a bound (`Satisfies`,
traits.unsatisfied-bounds), and that the type arguments of a use fit their parameters
(`TypeArgsFit`), each as a check that gives a proof.

The first two are the greatest sets of types closed under a step: a recursive type is a key type
when its parts are. The check collects the types that a type reaches through the step, then decides
that the step holds of each of them with its parts in the collection (`closed?`). The collection is a
guess: only that decision is trusted, and a type that reaches types without end, as a recursive
type at ever larger arguments does, is refused when the fuel runs out.
-/

namespace Stilt

namespace Check

/-! ## Types that a type reaches -/

/-- The types that `todo` reaches through `parts`, with `seen`, which `fuel` bounds. -/
def reach (parts : Ty → List Ty) : Nat → List Ty → List Ty → List Ty
  | 0, seen, _ | _, seen, [] => seen
  | n + 1, seen, τ :: todo =>
    if τ ∈ seen then reach parts n seen todo else reach parts n (τ :: seen) (parts τ ++ todo)

/-- The most types that `reach` visits. -/
def reachFuel : Nat := 2000

/-- A set of types closed under `Step` that holds `τ`: the types that `τ` reaches, each checked to
take the step within them. -/
def closed? (Step : (Ty → Prop) → Ty → Prop) (parts : Ty → List Ty)
    (step : (S : List Ty) → (σ : Ty) → { b : Bool // b = true → Step (· ∈ S) σ })
    (lacks : String) (τ : Ty) : Checked (∃ S : Ty → Prop, S τ ∧ ∀ σ, S σ → Step S σ) :=
  let S := reach parts reachFuel [] [τ]
  let why := s!"`{tyText τ}` {lacks}"
  if hτ : τ ∈ S then do
    let ⟨h⟩ ← Checked.all (P := Step (· ∈ S)) (fun σ =>
      if h : (step S σ).1 = true then .ok ⟨(step S σ).2 h⟩
      else .error (if σ = τ then why else s!"{why}, since `{tyText σ}` {lacks}")) S
    return ⟨(· ∈ S), hτ, h⟩
  else .error why

variable (D : Decls)

/-- The types of the parts of a declared type's values: a record's fields and a variant type's
payloads, at the type's arguments. -/
def declared : Ty → List Ty
  | .record R args => ((D.record? R).map fun r => (r.fieldsAt args).map Prod.snd).getD []
  | .variant T args => ((D.variant? T).map fun t => (t.ctorsAt args).flatMap Prod.snd).getD []
  | _ => []

/-! ## Key types -/

/-- The parts that a key type's own depend on. -/
def keyParts (τ : Ty) : List Ty :=
  match τ with
  | .tuple τs => τs
  | .list σ => [σ]
  | .record _ args | .variant _ args => args ++ declared D τ
  | _ => []

/-- `Decls.KeyStep` with the parts in `S`. -/
def keyStep? (S : List Ty) (τ : Ty) : { b : Bool // b = true → D.KeyStep (· ∈ S) τ } :=
  match τ with
  | .int _ | .bool | .str | .unit => ⟨true, fun _ => trivial⟩
  | .tuple κs => ⟨decide (∀ κ ∈ κs, κ ∈ S), of_decide_eq_true⟩
  | .list κ => ⟨decide (κ ∈ S), of_decide_eq_true⟩
  | .record R args =>
    match hr : D.record? R with
    | none => ⟨false, nofun⟩
    | some r =>
      ⟨decide ((D.traitImpl? "Eq" (.record R)).isNone ∧ (D.traitImpl? "Hash" (.record R)).isNone ∧
          (∀ κ ∈ args, κ ∈ S) ∧ ∀ f ∈ r.fieldsAt args, f.2 ∈ S), fun h =>
        have h := of_decide_eq_true h
        ⟨h.1, h.2.1, h.2.2.1, r, hr, h.2.2.2⟩⟩
  | .variant T args =>
    match ht : D.variant? T with
    | none => ⟨false, nofun⟩
    | some t =>
      ⟨decide ((D.traitImpl? "Eq" (.variant T)).isNone ∧ (D.traitImpl? "Hash" (.variant T)).isNone ∧
          (∀ κ ∈ args, κ ∈ S) ∧ ∀ c ∈ t.ctorsAt args, ∀ τ ∈ c.2, τ ∈ S), fun h =>
        have h := of_decide_eq_true h
        ⟨h.1, h.2.1, h.2.2.1, t, ht, h.2.2.2⟩⟩
  | .float _ | .never | .map .. | .set _ | .param _ | .fn .. | .view _ | .shared _ | .value _ =>
    ⟨false, nofun⟩

/-- That a type is a key type of the program (std.map-key-bounds). -/
def key? (κ : Ty) : Checked (D.Key κ) :=
  closed? D.KeyStep (keyParts D) (keyStep? D) "is no key type" κ

/-- Whether a type is one that a map can find by its parts. -/
def tyKey : (κ : Ty) → Checked κ.Key
  | .int k => .ok ⟨.int k⟩
  | .bool => .ok ⟨.bool⟩
  | .str => .ok ⟨.str⟩
  | .unit => .ok ⟨.unit⟩
  | .list κ => do let ⟨h⟩ ← tyKey κ; return ⟨.list h⟩
  | .tuple κs => do let ⟨h⟩ ← tysKey κs; return ⟨.tuple h⟩
  | .record R κs => do let ⟨h⟩ ← tysKey κs; return ⟨.record R h⟩
  | .variant T κs => do let ⟨h⟩ ← tysKey κs; return ⟨.variant T h⟩
  | κ => .error s!"`{tyText κ}` is no key type"
where
  tysKey : (κs : List Ty) → Checked (∀ κ ∈ κs, κ.Key)
    | [] => .ok ⟨nofun⟩
    | κ :: κs => do
      let ⟨h⟩ ← tyKey κ
      let ⟨hs⟩ ← tysKey κs
      return ⟨List.forall_mem_cons.2 ⟨h, hs⟩⟩

/-! ## Traits of the prelude -/

/-- The parts whose impls a structural impl calls. -/
def implParts (t : PreludeTrait) (τ : Ty) : List Ty :=
  match τ with
  | .tuple τs => τs
  | .list σ => [σ]
  | .record .. | .variant .. => declared D τ
  | .map κ υ => if t = .show then [κ, υ] else [υ]
  | .set κ => if t = .show then [κ] else []
  | _ => []

/-- Whether a check succeeds, as a decision of what it proves when it does and a refusal
otherwise. -/
private def proved {P : Prop} (c : Checked P) : { b : Bool // b = true → P } :=
  match c with
  | .ok h => ⟨true, fun _ => h.down⟩
  | .error _ => ⟨false, nofun⟩

/-- `Decls.ImplStep` with the key types of a map or a set checked, and the parts in `S`. -/
def implStep? (scope : RowScope) (t : PreludeTrait) (S : List Ty) (τ : Ty) :
    { b : Bool // b = true → D.ImplStep scope t (· ∈ S) τ } :=
  let keyed (κ : Ty) : { b : Bool // b = true → κ.Key ∧ D.Key κ } :=
    ⟨(proved (tyKey κ)).1 && (proved (key? D κ)).1, fun h => by
      rw [Bool.and_eq_true] at h
      exact ⟨(proved (tyKey κ)).2 h.1, (proved (key? D κ)).2 h.2⟩⟩
  match τ with
  | .int _ | .bool | .str | .unit | .never => ⟨true, fun _ => trivial⟩
  | .float _ => ⟨t != .hash, fun h => by simpa [Decls.ImplStep] using h⟩
  | .tuple τs => ⟨decide (∀ τ ∈ τs, τ ∈ S), of_decide_eq_true⟩
  | .list σ => ⟨decide (σ ∈ S), of_decide_eq_true⟩
  | .record R args =>
    match hr : D.record? R with
    | none => ⟨false, nofun⟩
    | some r =>
      ⟨decide (D.structuralAt t (.record R) = true ∧ args.length = r.typeParams.length ∧
          ∀ f ∈ r.fieldsAt args, f.2 ∈ S), fun h =>
        have h := of_decide_eq_true h
        ⟨h.1, r, hr, h.2⟩⟩
  | .variant T args =>
    match hv : D.variant? T with
    | none => ⟨false, nofun⟩
    | some v =>
      ⟨decide (D.structuralAt t (.variant T) = true ∧ args.length = v.typeParams.length ∧
          ∀ c ∈ v.ctorsAt args, ∀ τ ∈ c.2, τ ∈ S), fun h =>
        have h := of_decide_eq_true h
        ⟨h.1, v, hv, h.2⟩⟩
  | .map κ υ =>
    match t with
    | .eq => ⟨(keyed κ).1 && decide (υ ∈ S), fun h => by
        rw [Bool.and_eq_true] at h
        exact ⟨((keyed κ).2 h.1).1, ((keyed κ).2 h.1).2, of_decide_eq_true h.2⟩⟩
    | .show => ⟨decide (κ ∈ S ∧ υ ∈ S), of_decide_eq_true⟩
    | .ord | .hash => ⟨false, nofun⟩
  | .set κ =>
    match t with
    | .eq => ⟨(keyed κ).1, (keyed κ).2⟩
    | .show => ⟨decide (κ ∈ S), of_decide_eq_true⟩
    | .ord | .hash => ⟨false, nofun⟩
  | .param p => ⟨scope.types.any fun q => q.name == p && q.bounds.contains t.name, fun h => by
      obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      exact ⟨q, hq, h⟩⟩
  | .fn .. | .view _ | .shared _ | .value _ => ⟨false, nofun⟩

/-- That a type implements a trait of the prelude, through the built-in impls, the structural ones
and the bounds of the type parameters in scope. -/
def implements? (scope : RowScope) (t : PreludeTrait) (τ : Ty) : Checked (D.Implements scope t τ) :=
  closed? (D.ImplStep scope t) (implParts D t) (implStep? D scope t) s!"doesn't implement `{t.name}`" τ

/-! ## Bounds -/

variable (scope : RowScope)

/-- That a type meets a bound (traits.unsatisfied-bounds), through the impls of at most `fuel`
types inside one another. -/
def satisfies? : (fuel : Nat) → (τ : Ty) → (B : Name) → Checked (Satisfies D scope τ B)
  | 0, τ, B => .error s!"`{tyText τ}` nests too many impls of `{B}`"
  | n + 1, τ, B =>
    match hB : PreludeTrait.ofName? B with
    | some t => do
      let ⟨h⟩ ← implements? D scope t τ
      return ⟨.prelude hB h⟩
    | none =>
      let why := s!"`{tyText τ}` doesn't implement `{B}`"
      match τ with
      | .param P =>
        match hq : scope.types.find? fun q => q.name == P && q.bounds.contains B with
        | some q => .ok ⟨by
            have h := List.find?_some hq
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
            exact h.1 ▸ .param (List.mem_of_find?_eq_some hq) h.2⟩
        | none => .error why
      | τ =>
        match hh : τ.head? with
        | none => .error why
        | some h =>
          match hi : D.traitImpl? B h with
          | none => .error why
          | some i =>
            if hc : i.typeParams.length = τ.args.length ∧ (∀ a ∈ τ.args, a.ViewsViewable) ∧
                ∀ pa ∈ i.typeParams.zip τ.args, pa.1.takes scope.types pa.2 = true then do
              let ⟨hs⟩ ← Checked.all (P := fun pa : TypeParam × Ty =>
                  ∀ B' ∈ pa.1.bounds, Satisfies D scope pa.2 B')
                (fun pa => Checked.all (fun B' => satisfies? n pa.2 B') pa.1.bounds)
                (i.typeParams.zip τ.args)
              return ⟨.impl hB hh hi hc.1 hc.2.1 hc.2.2 hs⟩
            else .error s!"{why}: its arguments don't fit the impl's parameters"

/-- The deepest nesting of impls that a bound is checked through. -/
def boundFuel : Nat := 100

/-- The arguments that a type gives a trait's parameters (traits.trait-arguments). -/
def traitArgs? (τ : Ty) (B : Name) (args : List Ty) : Checked (TraitArgs D scope τ B args) :=
  let why := s!"`{tyText τ}` gives `{B}` other arguments than `{tysText args}`"
  if hp : ∃ p ∈ scope.types, τ = .param p.name ∧ B ∈ p.bounds ∧ p.argsOf B = some args then
    .ok ⟨.inl hp⟩
  else
    match hh : τ.head? with
    | none => .error why
    | some h =>
      match hi : D.traitImpl? B h with
      | none => .error why
      | some i =>
        if hc : i.typeParams.length = τ.args.length ∧
            i.args.map (Ty.substTys (i.typeArgs τ.args)) = args then
          .ok ⟨.inr ⟨h, i, hh, hi, hc⟩⟩
        else .error why

/-- That a type has a field that a record bound names (records.record-bounds). -/
def fieldOf? (τ : Ty) (f : Name) (T : Ty) : Checked (FieldOf D scope τ f T) :=
  let why := s!"`{tyText τ}` has no field `{f}` of type `{tyText T}`"
  match τ with
  | .record R args =>
    match hr : D.record? R with
    | none => .error why
    | some r =>
      if h : args.length = r.typeParams.length ∧ (r.fieldsAt args).lookup f = some T then
        .ok ⟨.inl ⟨R, args, r, rfl, hr, h⟩⟩
      else .error why
  | .param P =>
    if h : ∃ p ∈ scope.types, Ty.param P = .param p.name ∧ p.fields.lookup f = some T then
      .ok ⟨.inr h⟩
    else .error why
  | _ => .error why

/-- What `TypeArgsFit` asks of one parameter and its argument, where `ps` are the use's
parameters and `τs` its arguments. -/
def ArgFits (ps : List TypeParam) (τs : List Ty) (p : TypeParam) (τ : Ty) : Prop :=
  τ.Closed ∧ τ.WellFormed scope ∧ (∀ B ∈ p.bounds, Satisfies D scope τ B ∧
      ∀ args, p.argsOf B = some args → (∀ a ∈ args, ∀ T ∈ a.params, T ∈ ps.map TypeParam.name) ∧
        TraitArgs D scope τ B (args.map (Ty.substTys ((ps.map TypeParam.name).zip τs)))) ∧
    (∀ fT ∈ p.fields, (∀ T ∈ fT.2.params, T ∈ ps.map TypeParam.name) ∧
      FieldOf D scope τ fT.1 (fT.2.substTys ((ps.map TypeParam.name).zip τs))) ∧
    p.takes scope.types τ = true

/-- Checks one argument of a use against its parameter. -/
def argFits? (ps : List TypeParam) (τs : List Ty) (p : TypeParam) (τ : Ty) :
    Checked (ArgFits D scope ps τs p τ) := do
  let s := (ps.map TypeParam.name).zip τs
  if h : τ.Closed ∧ τ.WellFormed scope ∧ p.takes scope.types τ = true then
    let ⟨hb⟩ ← Checked.all (P := fun B => Satisfies D scope τ B ∧ ∀ args, p.argsOf B = some args →
        (∀ a ∈ args, ∀ T ∈ a.params, T ∈ ps.map TypeParam.name) ∧
          TraitArgs D scope τ B (args.map (Ty.substTys s))) (fun B => do
      let ⟨hs⟩ ← satisfies? D scope boundFuel τ B
      match ha : p.argsOf B with
      | none => return ⟨hs, fun _ h => by rw [ha] at h; cases h⟩
      | some args =>
        if hn : ∀ a ∈ args, ∀ T ∈ a.params, T ∈ ps.map TypeParam.name then
          let ⟨ht⟩ ← traitArgs? D scope τ B (args.map (Ty.substTys s))
          return ⟨hs, fun args' h => by rw [ha] at h; cases h; exact ⟨hn, ht⟩⟩
        else throw s!"the bound `{B}` names a type parameter that the use doesn't give") p.bounds
    let ⟨hf⟩ ← Checked.all (P := fun fT => (∀ T ∈ fT.2.params, T ∈ ps.map TypeParam.name) ∧
        FieldOf D scope τ fT.1 (fT.2.substTys s)) (fun fT =>
      if hn : ∀ T ∈ fT.2.params, T ∈ ps.map TypeParam.name then do
        let ⟨h⟩ ← fieldOf? D scope τ fT.1 (fT.2.substTys s)
        return ⟨hn, h⟩
      else .error s!"the bound's field `{fT.1}` names a type parameter that the use doesn't give") p.fields
    return ⟨h.1, h.2.1, hb, hf, h.2.2⟩
  else throw s!"`{tyText τ}` is no argument that the parameter `{p.name}` takes here"

/-- That the type arguments of a use fit the parameters (traits.unsatisfied-bounds). -/
def typeArgsFit? (ps : List TypeParam) (τs : List Ty) : Checked (TypeArgsFit D scope ps τs) :=
  go ps τs
where
  go : (qs : List TypeParam) → (σs : List Ty) → Checked (Forall₂ (ArgFits D scope ps τs) qs σs)
    | [], [] => .ok ⟨.nil⟩
    | q :: qs, σ :: σs => do
      let ⟨h⟩ ← argFits? D scope ps τs q σ
      let ⟨hs⟩ ← go qs σs
      return ⟨.cons h hs⟩
    | _, _ => .error "the use gives another number of type arguments than the function has parameters"

/-- The arguments of a trait's parameters at which `Trait.m` names a function at a type
(traits.qualified-calls). -/
def methodAt? (τ : Ty) (Tr : Name) :
    Except Reason { args : List Ty // MethodAt D scope τ Tr args } :=
  let why := s!"`{tyText τ}` doesn't implement `{Tr}`"
  match τ with
  | .param P =>
    if hn : PreludeTrait.ofName? Tr = none then
      match hq : scope.types.find? fun q => q.name == P && q.bounds.contains Tr with
      | none => .error why
      | some q =>
        have h : Ty.param P = .param q.name ∧ Tr ∈ q.bounds := by
          have h := List.find?_some hq
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
          exact ⟨by rw [h.1], h.2⟩
        have hm := List.mem_of_find?_eq_some hq
        match ha : q.argsOf Tr with
        | some args => .ok ⟨args, .inl ⟨hn, q, hm, h.1, h.2, .inl ha⟩⟩
        | none =>
          match ht : D.trait? Tr with
          | none => .error why
          | some t =>
            if hp : t.params = [] then
              .ok ⟨[], .inl ⟨hn, q, hm, h.1, h.2, .inr ⟨rfl, t, ht, hp⟩⟩⟩
            else .error s!"the bound `{Tr}` leaves its arguments open"
    else .error why
  | τ =>
    match hh : τ.head? with
    | none => .error why
    | some h =>
      match hi : D.traitImpl? Tr h with
      | none => .error why
      | some i =>
        if hc : i.typeParams.length = τ.args.length ∧ (∀ a ∈ τ.args, a.ViewsViewable) ∧
            ∀ pa ∈ i.typeParams.zip τ.args, pa.1.takes scope.types pa.2 = true then do
          let ⟨hs⟩ ← Checked.all (P := fun pa : TypeParam × Ty =>
              ∀ B ∈ pa.1.bounds, Satisfies D scope pa.2 B)
            (fun pa => Checked.all (fun B => satisfies? D scope boundFuel pa.2 B) pa.1.bounds)
            (i.typeParams.zip τ.args)
          return ⟨_, .inr ⟨h, i, hh, hi, ⟨hc.1, hc.2.1, hs, hc.2.2⟩, rfl⟩⟩
        else .error s!"{why}: its arguments don't fit the impl's parameters"

end Check

end Stilt
