import Stilt.Staging.Walk
import Stilt.Staging.Made

/-!
# A function that reflects works on every value of its domain

`derive` is a function written once over shapes, as `std.json`'s writers are: at each type it
calls the impl of its guard when there is one, and otherwise reads the shape, gives the parts to
itself, and combines what they give. `derive_total`: on a type whose parts can all be reflected on
(`Reflectable`, what meta.types-without-shape checks where the function is instantiated), it has a
result for every value of the type, a recursive one included, since a value is finite. A type
without a shape is what stops it, as `derive_stuck` shows on a record that holds a function.
-/

namespace Stilt.Staging

variable {D : Decls} {R : Type}

/-- The parts that a derived function reads from a value, each with its type. -/
def Seen.parts : Shape → Seen → List (Ty × Value)
  | .option e, .option (some v) => [(e, v)]
  | .list e, .elems vs | .set e, .elems vs | .array _ e _, .elems vs => vs.map (e, ·)
  | .map k w, .entries es => es.flatMap fun e => [(k, e.1), (w, e.2)]
  | .tuple τs, .fields fs => τs.zip (fs.map Prod.snd)
  | .record _ fts, .fields fs => (fts.map Prod.snd).zip (fs.map Prod.snd)
  | .variants _ cs, .case C vs => ((cs.lookup C).getD []).zip vs
  | _, _ => []

/-- A function by reflection: what a guard's impl gives, if a type has one, and what it makes of
a value from its shape, what the accessors read and what the parts gave. -/
structure Derived (R : Type) where
  own : Ty → Option (Value → R)
  combine : Shape → Seen → List R → R

/-- The function at a type and a value. `none` is where it can go no further: no fuel, a type
without a shape, or a value that its accessors can't read. -/
def Derived.run (D : Decls) (F : Derived R) : Nat → Ty → Value → Option R
  | 0, _, _ => none
  | fuel + 1, τ, v => match F.own τ with
    | some f => some (f v)
    | none => do
      let S ← τ.shape D
      let s ← S.get v
      let rs ← (s.parts S).mapM fun p => F.run D fuel p.1 p.2
      pure (F.combine S s rs)

/-- A type that has its own impl of the guard. -/
def Derived.guarded (F : Derived R) (τ : Ty) : Bool := (F.own τ).isSome

theorem mem_zip_types : ∀ {vs : List Value} {τs : List Ty}, ValuesHaveTypes D vs τs →
    ∀ p ∈ τs.zip vs, ValueHasType D p.2 p.1 ∧ p.1 ∈ τs
  | _, _, .nil, p, h => by cases h
  | _, _, .cons hv hvs, p, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨hv, by simp⟩
    · exact ⟨(mem_zip_types hvs p h).1, List.mem_cons_of_mem _ (mem_zip_types hvs p h).2⟩

theorem fields_types : ∀ {fs : List (Name × Value)} {fts : List (Name × Ty)},
    FieldValuesHaveTypes D fs fts → ValuesHaveTypes D (fs.map Prod.snd) (fts.map Prod.snd)
  | _, _, .nil => .nil
  | _, _, .cons hv h => .cons hv (fields_types h)

theorem positionsFrom_snd (vs : List Value) : ∀ i, (positionsFrom i vs).map Prod.snd = vs := by
  induction vs with
  | nil => intro i; rfl
  | cons v vs ih => intro i; simp [positionsFrom, ih]

/-- Each part has the type that the shape gives it, a part of the type. -/
theorem parts_typed {S : Shape} {s : Seen} (h : SeenTyped D S s) :
    ∀ p ∈ s.parts S, ValueHasType D p.2 p.1 ∧ p.1 ∈ S.parts := by
  cases h with
  | int | float | bool | str | unit | none => intro p hp; cases hp
  | some h => intro p hp; rw [List.mem_singleton.1 hp]; exact ⟨h, by simp [Shape.parts]⟩
  | list h | set h | array h =>
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    exact ⟨h v hv, by simp [Shape.parts]⟩
  | map h =>
    intro p hp
    obtain ⟨e, he, hp⟩ := List.mem_flatMap.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(h e he).1, by simp [Shape.parts]⟩
    · exact ⟨(h e he).2, by simp [Shape.parts]⟩
  | tuple h =>
    intro p hp
    simp only [Seen.parts, positions, positionsFrom_snd] at hp
    exact mem_zip_types h p hp
  | record h => exact fun p hp => mem_zip_types (fields_types h) p hp
  | case hC h =>
    intro p hp
    simp only [Seen.parts, hC, Option.getD_some] at hp
    have := mem_zip_types h p hp
    exact ⟨this.1, List.mem_flatMap.2 ⟨_, mem_of_lookup hC, this.2⟩⟩

theorem mapM_total {α β : Type} {f : Nat → α → Option β}
    (hf : ∀ {n m a b}, n ≤ m → f n a = some b → f m a = some b) : ∀ {l : List α},
    (∀ a ∈ l, ∃ n b, f n a = some b) → ∃ n bs, l.mapM (f n) = some bs
  | [], _ => ⟨0, [], rfl⟩
  | a :: l, h => by
    obtain ⟨n, b, hb⟩ := h a (by simp)
    obtain ⟨m, bs, hbs⟩ := mapM_total (f := f) hf (l := l) fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨max n m, b :: bs, ?_⟩
    have hbs' : l.mapM (f (max n m)) = some bs := by
      clear h
      induction l generalizing bs with
      | nil => exact hbs
      | cons a l ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbs ⊢
        obtain ⟨c, hc, cs, hcs, he⟩ := hbs
        exact ⟨c, hf (Nat.le_max_right ..) hc, cs, ih cs hcs, he⟩
    simp only [List.mapM_cons, hf (Nat.le_max_left ..) hb, hbs']
    rfl

/-! ## A part is smaller than its value -/

theorem size_elem {v : Value} {vs : List Value} (h : v ∈ vs) : sizeOf v < sizeOf (Value.list vs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Value.list.sizeOf_spec]; omega

theorem size_field {R : Name} {p : Name × Value} {fs : List (Name × Value)} (h : p ∈ fs) :
    sizeOf p.2 < sizeOf (Value.record R fs) := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨f, v⟩ := p
  simp only [Value.record.sizeOf_spec, Prod.mk.sizeOf_spec] at this ⊢; omega

theorem size_payload {T C : Name} {v : Value} {vs : List Value} (h : v ∈ vs) :
    sizeOf v < sizeOf (Value.variant T C vs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Value.variant.sizeOf_spec]; omega

theorem size_listField {v w : Value} {f : Name} {vs : List Value} (h : v.listField? f = some vs)
    (hw : w ∈ vs) : sizeOf w < sizeOf v := by
  cases v with
  | record R fs =>
    simp only [Value.listField?, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    cases u with
    | list us =>
      cases h
      exact Nat.lt_trans (size_elem hw) (size_field (p := (f, .list _)) (mem_of_lookup hu))
    | _ => cases h
  | _ => cases h

theorem entry_mem : ∀ {vs : List Value} {es : List (Value × Value)}, vs.mapM Value.entry? = some es →
    ∀ e ∈ es, Value.list [e.1, e.2] ∈ vs
  | [], _, h, e, he => by cases h; cases he
  | v :: vs, _, h, e, he => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e', he', es, hes, h⟩ := h
    cases h
    rcases List.mem_cons.1 he with rfl | he
    · unfold Value.entry? at he'
      split at he' <;> cases he'
      simp
    · exact List.mem_cons_of_mem _ (entry_mem hes e he)

theorem parts_smaller {S : Shape} {v : Value} {s : Seen} (h : S.get v = some s) :
    ∀ p ∈ s.parts S, sizeOf p.2 < sizeOf v := by
  intro p hp
  unfold Shape.get at h
  split at h
  case h_9 =>
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
    exact size_listField hks hw
  case h_10 =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e, he, hp'⟩ := List.mem_flatMap.1 hp
    unfold Value.map? at hm
    split at hm
    · rename_i es ds hes _
      obtain ⟨es', hes', rfl⟩ := Option.map_eq_some_iff.1 hm
      have := size_listField hes (entry_mem hes' e he)
      have h₁ := size_elem (show e.1 ∈ [e.1, e.2] by simp)
      have h₂ := size_elem (show e.2 ∈ [e.1, e.2] by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> dsimp only <;> omega
    · cases hm
  all_goals cases h
  all_goals simp only [Seen.parts, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
  · subst hp; exact size_payload (by simp)
  · obtain ⟨w, hw, rfl⟩ := hp; exact size_elem hw
  · obtain ⟨w, hw, rfl⟩ := hp
    exact Nat.lt_trans (size_elem hw) (size_field (p := (_, .list _)) List.mem_cons_self)
  · obtain ⟨w, hw, he⟩ := List.mem_map.1 (List.of_mem_zip hp).2; exact he ▸ size_field hw
  · obtain ⟨w, hw, he⟩ := List.mem_map.1 (List.of_mem_zip hp).2; exact he ▸ size_field hw
  · exact size_payload (List.of_mem_zip hp).2

/-! ## The function is total -/

theorem Derived.run_mono (F : Derived R) : ∀ {n m : Nat} {p : Ty × Value} {r : R}, n ≤ m →
    F.run D n p.1 p.2 = some r → F.run D m p.1 p.2 = some r
  | 0, _, _, _, _, h => by cases h
  | _ + 1, 0, _, _, hn, _ => absurd hn (by omega)
  | n + 1, m + 1, (τ, v), r, hn, h => by
    simp only [Derived.run] at h ⊢
    cases hf : F.own τ with
    | some f => rw [hf] at h; exact h
    | none =>
      rw [hf] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨S, hS, s, hs, rs, hrs, h⟩ := h
      refine ⟨S, hS, s, hs, rs, ?_, h⟩
      clear h hs
      generalize s.parts S = ps at hrs ⊢
      induction ps generalizing rs with
      | nil => exact hrs
      | cons p ps ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrs ⊢
        obtain ⟨c, hc, cs, hcs, he⟩ := hrs
        exact ⟨c, Derived.run_mono F (by omega) hc, cs, ih cs hcs, he⟩

/-- **A function that reflects has a result on every value of a type that the check accepts**
(meta.types-without-shape, meta.accessor-effects), however deep the value and the type are. -/
theorem derive_total (F : Derived R) (hO : OptionDeclared D) (hA : D.Arrays) : ∀ {v : Value} {τ : Ty},
    ValueHasType D v τ → Reflectable D F.guarded τ → ∃ n r, F.run D n τ v = some r := by
  suffices hs : ∀ (k : Nat) {v : Value} {τ : Ty}, sizeOf v < k → ValueHasType D v τ →
      Reflectable D F.guarded τ → ∃ n r, F.run D n τ v = some r from fun {_ _} hv => hs _ (Nat.lt_succ_self _) hv
  intro k
  induction k with
  | zero => intro v τ h; exact absurd h (by omega)
  | succ k ih =>
    intro v τ hk hv hτ
    cases hf : F.own τ with
    | some f => exact ⟨1, f v, by simp only [Derived.run, hf]⟩
    | none =>
      have hg : F.guarded τ = false := by simp [Derived.guarded, hf]
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 ((hτ τ .refl).resolve_left (by simp [hg]))
      obtain ⟨s, hs, hst⟩ := get_typed hO hA hv hS
      obtain ⟨n, rs, hrs⟩ := mapM_total (f := fun n (p : Ty × Value) => F.run D n p.1 p.2)
        (l := s.parts S) (fun hn h => F.run_mono hn h) fun p hp => by
          have hp' := parts_typed hst p hp
          exact ih (Nat.lt_of_lt_of_le (parts_smaller hs p hp) (Nat.le_of_lt_succ hk)) hp'.1
            fun σ hσ => hτ σ (.step hg (shapeParts_of hS) hp'.2 hσ)
      exact ⟨n + 1, F.combine S s rs, by
        simp only [Derived.run, hf, hS, Option.bind_eq_bind, Option.bind_some, hs, hrs]; rfl⟩

/-- What a type without a shape does: no fuel gives a result, unless it has its own impl. -/
theorem derive_stuck (F : Derived R) {τ : Ty} (hg : F.guarded τ = false) (hS : τ.shape D = none)
    (n : Nat) (v : Value) : F.run D n τ v = none := by
  cases n with
  | zero => rfl
  | succ n =>
    have hf : F.own τ = none := by simpa [Derived.guarded] using hg
    simp only [Derived.run, hf, hS]
    rfl

end Stilt.Staging
