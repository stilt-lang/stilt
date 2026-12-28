import Stilt.Names.Uses

/-!
# A name where it stands

Where a name is written decides what it may be: a value in an expression, a type in a
signature, a trait in a bound (declarations.wrong-kind-of-name). A module has two namespaces,
and a name is read in one of them. This file proves that a reader needn't know it: a name is
right when something of the name fits the place (`right_iff`), an unknown name (E0211) when
nothing has the name (`unknown_iff`), and a wrong kind of name (E0212) when something has it and
nothing of the name fits (`wrong_iff`). It rests on each name being unique in its namespace
(`needs_unique`).

A variant of another module is written through the module that `use` binds, and each `pub` one
can be (`variant_named`, declarations.qualified-variants).

The model follows both implementations where two paragraphs disagree: a record type `Point`
used as a value is E0212 by declarations.wrong-kind-of-name, and E0211 by
declarations.unknown-names, since no value has the name.
-/

namespace Stilt.Names.Places

variable {α : Type}

/-- Where a name stands alone. -/
inductive Place where
  | value | type | bound | row
  deriving DecidableEq, Repr

/-- The namespace that a name is read in (declarations.name-lookup). -/
def Place.space : Place → Space
  | .value => .value
  | .type | .bound | .row => .type

def other : Space → Space
  | .value => .type
  | .type => .value

/-- What may stand at each place. A macro is called with a `!`, and is no value. -/
def fits : Place → Kind → Bool
  | .value, .variant | .value, .fn | .value, .const => true
  | .type, .type | .bound, .trait | .row, .effect => true
  | _, _ => false

/-- What fits a place is in the namespace that the place is read in. -/
theorem fits_space {p : Place} {k : Kind} (h : fits p k = true) : k.space = p.space := by
  cases p <;> cases k <;> simp_all [fits, Kind.space, Place.space]

/-- Whether what a name binds may stand at a place: a local is a value, and a module is
nothing that stands alone. -/
def Top.fits (p : Place) : Top α → Bool
  | .local => p = .value
  | .item _ i => Places.fits p i.kind
  | .module _ => false

/-- What a check says of a name. -/
inductive Verdict where
  | right
  /-- E0211, *unknown name*. -/
  | unknown
  /-- E0212, *wrong kind of name*. -/
  | wrong
  deriving DecidableEq, Repr

/-- A name that stands alone, checked as both implementations do: it is read in the namespace of
its place, and one that isn't there is sought in the other, to tell the two errors apart. -/
def judge (P : Modules α) (m : Module α) (locals : List String) (p : Place) (x : String) :
    Verdict :=
  match top P m locals p.space x with
  | some t => if Top.fits p t then .right else .wrong
  | none => if (top P m locals (other p.space) x).isSome then .wrong else .unknown

/-- What has the name `x` in the module, in either namespace: a local, or what the module
binds. -/
inductive Has (P : Modules α) (m : Module α) (locals : List String) (x : String) : Top α → Prop
  | local : x ∈ locals → Has P m locals x .local
  | binds {s t} : Binds P m s x t → Has P m locals x t

theorem has_of_top {P : Modules α} {m : Module α} {locals : List String} {s : Space} {x : String}
    {t : Top α} (h : top P m locals s x = some t) : Has P m locals x t := by
  rcases binds_of_top h with ⟨rfl, hx, _⟩ | h
  · exact .local hx
  · exact .binds h

theorem top_isSome {P : Modules α} {m : Module α} {locals : List String} {s : Space}
    {x : String} : (top P m locals s x).isSome = true ↔
      (s = .value ∧ x ∈ locals) ∨ ∃ t, Binds P m s x t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    rcases binds_of_top ht with ⟨_, hx, hs⟩ | h
    · exact .inl ⟨hs, hx⟩
    · exact .inr ⟨t, h⟩
  · rintro (⟨rfl, hx⟩ | ⟨t, h⟩)
    · simp [top, hx]
    · obtain ⟨t', h⟩ := top_of_binds (locals := locals) h
      simp [h]

theorem not_bound {P : Modules α} {m : Module α} {locals : List String} {s : Space} {x : String}
    (h : top P m locals s x = none) :
    (s = .value → x ∉ locals) ∧ ∀ t, ¬Binds P m s x t := by
  have : ¬(top P m locals s x).isSome = true := by simp [h]
  rw [top_isSome, not_or] at this
  exact ⟨fun hs hx => this.1 ⟨hs, hx⟩, fun t ht => this.2 ⟨t, ht⟩⟩

/-- A name is unknown exactly when nothing in the module has it, in either namespace: no local,
no item, no import and nothing of the prelude (declarations.unknown-names). That a body reports
each once is `reported_once`, in `Stilt.Names.Repeats`. -/
theorem unknown_iff {P : Modules α} {m : Module α} {locals : List String} {p : Place}
    {x : String} : judge P m locals p x = .unknown ↔ ∀ t, ¬Has P m locals x t := by
  have both : ∀ s, s = p.space ∨ s = other p.space := by
    intro s; cases p <;> cases s <;> simp [Place.space, other]
  unfold judge
  constructor
  · intro h
    split at h
    · split at h <;> cases h
    · next h1 =>
        split at h
        · cases h
        · next h2 =>
            have h2 : top P m locals (other p.space) x = none := by simpa using h2
            have none : ∀ s, (s = .value → x ∉ locals) ∧ ∀ t, ¬Binds P m s x t := fun s => by
              rcases both s with rfl | rfl
              · exact not_bound h1
              · exact not_bound h2
            rintro t (hx | ht)
            · exact (none .value).1 rfl hx
            · exact (none _).2 _ ht
  · intro h
    have none : ∀ s, top P m locals s x = none := fun s => by
      cases ht : top P m locals s x with
      | none => rfl
      | some t => exact absurd (has_of_top ht) (h t)
    simp [none]

/-- A name is right exactly when something of the name fits the place: a reader who knows of an
item that fits needn't ask which namespace it is in, or what else has the name
(declarations.wrong-kind-of-name). A local stands before an item of its name. -/
theorem right_iff {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P)
    {locals : List String} {p : Place} {x : String} :
    judge P m locals p x = .right ↔ ∃ t, Has P m locals x t ∧ Top.fits p t = true := by
  unfold judge
  constructor
  · intro h
    split at h
    · next t ht =>
        split at h
        · next hf => exact ⟨t, has_of_top ht, hf⟩
        · cases h
    · split at h <;> cases h
  · rintro ⟨t, h, hf⟩
    cases h with
    | «local» hx =>
        have hp : p = .value := by simpa [Top.fits] using hf
        subst hp
        have : top P m locals .value x = some .local := by simp [top, hx]
        simp [Place.space, this, Top.fits]
    | binds h =>
        rename_i s
        have hs : s = p.space := by
          cases h with
          | own _ _ h => exact h ▸ fits_space hf
          | prelude _ _ h => exact h ▸ fits_space hf
          | use _ _ _ => simp [Top.fits] at hf
        subst hs
        by_cases hx : p.space = .value ∧ x ∈ locals
        · have hp : p = .value := by cases p <;> simp_all [Place.space]
          subst hp
          have : top P m locals .value x = some .local := by simp [top, hx.2]
          simp [Place.space, this, Top.fits]
        · have := (top_iff hP hm (locals := locals) (fun e he => hx ⟨e, he⟩)).mpr h
          simp [this, hf]

/-- And it is of the wrong kind exactly when something has the name and nothing of the name
fits (declarations.wrong-kind-of-name).

Missing from declarations.wrong-kind-of-name: a path of several names. -/
theorem wrong_iff {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P)
    {locals : List String} {p : Place} {x : String} :
    judge P m locals p x = .wrong ↔
      (∃ t, Has P m locals x t) ∧ ∀ t, Has P m locals x t → Top.fits p t = false := by
  have hr := right_iff hP hm (locals := locals) (p := p) (x := x)
  have hu := unknown_iff (P := P) (m := m) (locals := locals) (p := p) (x := x)
  constructor
  · intro h
    rw [h] at hr hu
    refine ⟨Classical.byContradiction fun hn => ?_, fun t ht => ?_⟩
    · have := hu.mpr fun t ht => hn ⟨t, ht⟩
      cases this
    · cases hf : Top.fits p t with
      | false => rfl
      | true => have := hr.mpr ⟨t, ht, hf⟩; cases this
  · rintro ⟨⟨t, ht⟩, hf⟩
    cases h : judge P m locals p x with
    | wrong => rfl
    | unknown => exact absurd ht (hu.mp h t)
    | right =>
        obtain ⟨u, hu, hf'⟩ := hr.mp h
        rw [hf u hu] at hf'
        cases hf'

/-- A `pub` variant of a module that `use` binds is named by the module's name and its own, in
an expression of any body, and by its bare name in no module but its own and the prelude's
(declarations.qualified-variants). -/
theorem variant_named {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P)
    {locals : List String} (hl : LocalsOk m locals) {n : ModName} (hn : n ∈ m.uses)
    {c : String} (hc : n.getLast? = some c) (hcase : ∀ t, ¬Binds P m .type c t)
    {v : Item α} (hv : v ∈ P.items n) (hk : v.kind = .variant) (hpub : v.isPub = true) :
    resolve P m locals .value [c, v.name] = .item n v [] ∧
      (resolve P m locals .value [v.name] = .item n v [] → n = m.name ∨ n = prelude) := by
  refine ⟨?_, fun h => qualified h⟩
  rw [import_not_captured hP hm hl hn hc hcase]
  have hs : v.space = .value := by simp [Item.space, hk, Kind.space]
  have : named (P.items n) .value v.name = some v := by
    cases hf : named (P.items n) .value v.name with
    | none => exact absurd (List.find?_eq_none.mp hf v hv) (by simp [hs])
    | some j =>
        obtain ⟨a, b, d⟩ := named_mem hf
        rw [hP.one a hv b (d.trans hs.symm)]
  have : named (seen m.name P.items n) .value v.name = some v :=
    named_seen this (by simp [hpub])
  simp [walk, pick, this, ofItem, hpub]

/-! ## Examples -/

/-- A module with a record type, a trait, a constant and an import. -/
def shapes : Module Unit :=
  ⟨["main"], [⟨"Point", .type, true, ()⟩, ⟨"Area", .trait, true, ()⟩,
    ⟨"LIMIT", .const, true, ()⟩], [["std", "fs"]]⟩

/-- The paragraph's examples: a record type and a module used as values, a trait used as a type,
a type named as a bound and a constant where a type stands are E0212. So `let m = fs` after
`use std.fs` is one, as a module is no value (program.one-value-namespace). A name of nothing is
E0211. -/
example :
    let at_ := judge [shapes] shapes ["x"]
    [at_ .value "Point", at_ .value "fs", at_ .type "Area", at_ .bound "Point",
      at_ .type "LIMIT"] = [.wrong, .wrong, .wrong, .wrong, .wrong] ∧
    [at_ .value "nope", at_ .type "Nope"] = [.unknown, .unknown] ∧
    [at_ .value "x", at_ .value "LIMIT", at_ .type "Point", at_ .bound "Area"] =
      [.right, .right, .right, .right] := by decide

/-- With a type and a trait of one name (E0208), a bound finds the type first, and is E0212
though a trait of the name is there: `right_iff` needs the check. -/
theorem needs_unique :
    let m : Module Unit := ⟨["main"], [⟨"Area", .type, true, ()⟩, ⟨"Area", .trait, true, ()⟩], []⟩
    judge [m] m [] .bound "Area" = .wrong ∧
      ∃ t, Has [m] m [] "Area" t ∧ Top.fits .bound t = true :=
  ⟨by decide, _, .binds (.own (.tail _ (.head _)) rfl rfl), rfl⟩

end Stilt.Names.Places
