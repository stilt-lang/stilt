import Stilt.Staging.Made

/-!
# The fields and the cases that a shape gives

`build` is `fields.build(f)` over any state that `f` reads and writes and any error that it
raises. `build_calls`: it calls `f` once on each field, in the order of the declaration, and on
none after a call that raises. `build_typed`: it makes a value of the type when `f` gives each
field a value of the field's type, which is what `f: fn<F>(meta.Field<T, F>) -> F` says.

`one_case`: of the cases of a declared variant type, `get` is `Some` of one, the variant that the
value is, and `None` of every other; and a case's `get` gives back what its `make` was given.
-/

namespace Stilt.Staging

variable {D : Decls} {σ ε : Type}

/-! ## Building a record -/

/-- `fields.build(f)`: the fields' values, from the state before the first call. -/
def build (f : Name × Ty → σ → Except ε Value × σ) : List (Name × Ty) → σ →
    Except ε (List (Name × Value)) × σ
  | [], s => (.ok [], s)
  | fd :: fds, s => match f fd s with
    | (.error e, s') => (.error e, s')
    | (.ok v, s') => match build f fds s' with
      | (.error e, s'') => (.error e, s'')
      | (.ok vs, s'') => (.ok ((fd.1, v) :: vs), s'')

/-- `f`, with a log of the fields that it is called on. -/
def logged (f : Name × Ty → σ → Except ε Value × σ) (fd : Name × Ty) (s : List (Name × Ty) × σ) :
    Except ε Value × (List (Name × Ty) × σ) :=
  ((f fd s.2).1, s.1 ++ [fd], (f fd s.2).2)

/-- The fields that `build` calls `f` on: all of them when it makes a value, and otherwise those
up to the first one whose call raises. -/
def Called (f : Name × Ty → σ → Except ε Value × σ) (fds : List (Name × Ty)) :
    Except ε (List (Name × Value)) → List (Name × Ty) → Prop
  | .ok _, called => called = fds
  | .error e, called => ∃ pre fd post s, fds = pre ++ fd :: post ∧ called = pre ++ [fd] ∧ (f fd s).1 = .error e

/-- **`build` calls `f` once on each field, in order, and on no field after a call that raises**
(meta.building), and it does with the state what those calls do. -/
theorem build_calls (f : Name × Ty → σ → Except ε Value × σ) : ∀ (fds : List (Name × Ty))
    (log : List (Name × Ty)) (s : σ), ∃ called,
      build (logged f) fds (log, s) = ((build f fds s).1, log ++ called, (build f fds s).2) ∧
      Called f fds (build f fds s).1 called
  | [], log, s => ⟨[], by simp [build], rfl⟩
  | fd :: fds, log, s => by
    cases hf : f fd s with
    | mk r s' =>
      cases r with
      | error e =>
        exact ⟨[fd], by simp [build, logged, hf], by
          simp only [build, hf]; exact ⟨[], fd, fds, s, rfl, rfl, by rw [hf]⟩⟩
      | ok v =>
        obtain ⟨called, h, hc⟩ := build_calls f fds (log ++ [fd]) s'
        refine ⟨fd :: called, ?_⟩
        simp only [build, logged, hf, h]
        cases hb : build f fds s' with
        | mk r s'' =>
          rw [hb] at hc
          cases r with
          | ok vs => exact ⟨by simp, by simp only [Called] at hc ⊢; rw [hc]⟩
          | error e =>
            obtain ⟨pre, fd', post, t, h₁, h₂, h₃⟩ := hc
            exact ⟨by simp, fd :: pre, fd', post, t, by rw [h₁]; rfl, by rw [h₂]; rfl, h₃⟩

/-- **What `build` makes has the type**, when `f` gives each field a value of its type. -/
theorem build_typed {f : Name × Ty → σ → Except ε Value × σ} : ∀ {fds : List (Name × Ty)}
    {vs : List (Name × Value)} {s s' : σ},
    (∀ fd ∈ fds, ∀ s v s', f fd s = (.ok v, s') → ValueHasType D v fd.2) →
    build f fds s = (.ok vs, s') → FieldValuesHaveTypes D vs fds
  | [], _, _, _, _, h => by cases h; exact .nil
  | (n, τ) :: fds, _, s, _, hf, h => by
    simp only [build] at h
    split at h
    · cases h
    · rename_i v s₁ hv
      split at h
      · cases h
      · rename_i vs s₂ hvs
        cases h
        exact .cons (hf (n, τ) (by simp) _ _ _ hv)
          (build_typed (fun fd hfd => hf fd (List.mem_cons_of_mem _ hfd)) hvs)

/-- A record that `build` makes is a value of its type. -/
theorem build_record {f : Name × Ty → σ → Except ε Value × σ} {R : Name} {args : List Ty} {r : RecordDecl}
    {vs : List (Name × Value)} {s s' : σ} (hr : D.record? R = some r)
    (hf : ∀ fd ∈ r.fieldsAt args, ∀ s v s', f fd s = (.ok v, s') → ValueHasType D v fd.2)
    (h : build f (r.fieldsAt args) s = (.ok vs, s')) : ValueHasType D (.record R vs) (.record R args) :=
  .record hr (build_typed hf h)

/-! ## Reading fields -/

/-- `field.get(value)`, for the field `n`. -/
def fieldGet (n : Name) : Value → Option Value
  | .record _ fs => fs.lookup n
  | _ => none

theorem lookup_of_nodup {β : Type} : ∀ {l : List (Name × β)}, (l.map Prod.fst).Nodup → ∀ {p : Name × β},
    p ∈ l → l.lookup p.1 = some p.2
  | (k, b) :: l, hnd, p, hp => by
    have hnd := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · rw [List.lookup_cons, show (p.1 == k) = false from
        beq_eq_false_iff_ne.2 fun he => hnd.1 (List.mem_map.2 ⟨p, hp, he⟩)]
      exact lookup_of_nodup hnd.2 hp

theorem field_names : ∀ {fs : List (Name × Value)} {fds : List (Name × Ty)},
    FieldValuesHaveTypes D fs fds → fs.map Prod.fst = fds.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [field_names h]

theorem fields_at : ∀ {fs : List (Name × Value)} {fds : List (Name × Ty)}, FieldValuesHaveTypes D fs fds →
    ∀ (i : Nat) (h : i < fds.length), ∃ v, fs[i]? = some (fds[i].1, v) ∧ ValueHasType D v fds[i].2
  | _, _, .cons hv _, 0, _ => ⟨_, rfl, hv⟩
  | _, _, .cons _ hvs, i + 1, h => fields_at hvs i (by simpa using h)

/-- **The field at an index has the name that its declaration gives, and `get` gives its value**,
of the type that the field is declared with (meta.fields). -/
theorem field_typed {fs : List (Name × Value)} {fds : List (Name × Ty)} {R : Name}
    (h : FieldValuesHaveTypes D fs fds) (hnd : (fds.map Prod.fst).Nodup) (i : Nat) (hi : i < fds.length) :
    ∃ v, fs[i]? = some (fds[i].1, v) ∧ fieldGet fds[i].1 (.record R fs) = some v ∧
      ValueHasType D v fds[i].2 := by
  obtain ⟨v, hv, ht⟩ := fields_at h i hi
  exact ⟨v, hv, lookup_of_nodup (field_names h ▸ hnd) (p := (fds[i].1, v)) (List.mem_of_getElem? hv), ht⟩

/-- **`fields.build(f => f.get(value))` is the value** (meta.building, meta.fields): `f` gives each
field its own value, and `build` puts them back in their order. -/
theorem build_get {f : Name × Ty → σ → Except ε Value × σ} : ∀ {fs : List (Name × Value)}
    {fds : List (Name × Ty)}, FieldValuesHaveTypes D fs fds → ∀ s,
    (∀ (i : Nat) (h : i < fds.length) v, fs[i]? = some (fds[i].1, v) → ∀ s, f fds[i] s = (.ok v, s)) →
    build f fds s = (.ok fs, s)
  | _, _, .nil, _, _ => rfl
  | _, _, .cons (declared := fds) hv hvs, s, hf => by
    have h₀ := hf 0 (by simp) _ rfl s
    have h := build_get hvs s fun i hi v hv s => hf (i + 1) (by simpa using hi) v (by simpa using hv) s
    simp only [List.getElem_cons_zero] at h₀
    simp only [build, h₀, h]

/-! ## The cases of a variant type -/

/-- `case.get(value)`, for the variant `C`. -/
def caseGet (C : Name) : Value → Option (List Value)
  | .variant _ C' vs => if C' = C then some vs else none
  | _ => none

/-- **A value is one case of its type, and `get` finds it alone** (meta.variant-cases): `get` is
`Some` of the payload, at the types of its fields, for that case, and `None` for every other. -/
theorem one_case (hD : D.WellFormed) {T : Name} {args : List Ty} {t : VariantDecl} {v : Value}
    (ht : D.variant? T = some t) (hv : ValueHasType D v (.variant T args)) :
    ∃ c ∈ t.ctorsAt args, ∃ vs, v = .variant T c.1 vs ∧ caseGet c.1 v = some vs ∧
      ValuesHaveTypes D vs c.2 ∧ ∀ c' ∈ t.ctorsAt args, c' ≠ c → caseGet c'.1 v = none := by
  have hnd : ((t.ctorsAt args).map Prod.fst).Nodup := by
    have : (t.ctorsAt args).map Prod.fst = t.ctors.map Prod.fst := by
      simp [VariantDecl.ctorsAt, Function.comp_def]
    rw [this]; exact hD.ctorNames t (List.mem_of_find?_eq_some ht)
  cases hv with
  | @variant _ _ t' C τs vs ht' hC hvs =>
    rw [ht] at ht'
    cases ht'
    refine ⟨(C, τs), mem_of_lookup hC, vs, rfl, by simp [caseGet], hvs, fun c' hc' hne => ?_⟩
    refine ite_eq_right fun he : C = c'.1 => hne ?_
    have := lookup_of_nodup hnd hc'
    rw [← he, hC] at this
    cases this
    subst he
    rfl
  | closure h => cases h
  | function _ _ _ _ h => cases h

/-- A case's `get` of what its own `make` gives is its payload, and another's is `None`. -/
theorem caseGet_make (T C C' : Name) (vs : List Value) :
    caseGet C (.variant T C vs) = some vs ∧ (C' ≠ C → caseGet C' (.variant T C vs) = none) :=
  ⟨ite_eq_left rfl, fun h => ite_eq_right fun he => h he.symm⟩

/-! ## Examples -/

private def point : List (Name × Ty) := [("x", .i64), ("y", .i64), ("z", .i64)]

/-- A function that numbers the fields, and raises at the field `z`. -/
private def number (fd : Name × Ty) (n : Int) : Except String Value × Int :=
  if fd.1 = "z" then (.error "z", n) else (.ok (.int n), n + 1)

example : build number (point.take 2) 0 = (.ok [("x", .int 0), ("y", .int 1)], 2) := rfl

/-- The call on `z` raises, so `build` raises, after two calls that gave a value. -/
example : build number point 0 = (.error "z", 2) := rfl

end Stilt.Staging
