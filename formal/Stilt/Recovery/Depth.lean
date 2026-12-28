import Stilt.Recovery.Made

/-!
# The depth of a type is the least nesting of its values

`Stilt.Recovery.Minimal` computes the depth from the declarations, by the recursion that
tests.minimal-values gives. The paragraph also says what the number is: the least nesting of
tuples, records and variants in one of the type's values. `depth_least` proves that the two
agree, and that the minimal value is one that nests no deeper.
-/

namespace Stilt.Recovery

mutual

/-- How deep a value nests tuples, records and variants, without looking into a list or a
map. -/
def nesting : Value → Nat
  | .record R fs => if R = mapName then 0 else nestingFields fs + 1
  | .variant _ _ vs => nestingAll vs + 1
  | _ => 0

/-- The deepest nesting of the values. -/
def nestingAll : List Value → Nat
  | [] => 0
  | v :: vs => max (nesting v) (nestingAll vs)

/-- The deepest nesting of the fields. -/
def nestingFields : List (Name × Value) → Nat
  | [] => 0
  | (_, v) :: fs => max (nesting v) (nestingFields fs)

end

/-- No declaration has the name that the model gives to a map's record. -/
def NoMapName (D : Decls) : Prop := D.record? mapName = none

theorem nesting_mapOf (es : List (Value × Value)) (d : Option Value) :
    nesting (.mapOf es d) = 0 := by simp [Value.mapOf, nesting]

theorem nestingFields_zip : ∀ (ns : List Name) (vs : List Value), ns.length = vs.length →
    nestingFields (ns.zip vs) = nestingAll vs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | n :: ns, v :: vs, h => by
    simp only [List.zip_cons_cons, nestingFields, nestingAll,
      nestingFields_zip ns vs (by simpa using h)]

theorem nestingFields_positions (vs : List Value) : ∀ i,
    nestingFields (positionsFrom i vs) = nestingAll vs := by
  induction vs with
  | nil => intro _; rfl
  | cons v vs ih => intro i; simp [positionsFrom, nestingFields, nestingAll, ih]

theorem nesting_tuple (vs : List Value) : nesting (.tuple vs) = nestingAll vs + 1 := by
  have h : tupleName ≠ mapName := by decide
  simp only [Value.tuple, nesting, h, ite_false, positions, nestingFields_positions]

/-- The types of a list hold what the list's type does, when all its parts do. -/
def AllBuilt (D : Decls) (τ : Ty) : Prop := ∀ σ, Held D τ σ → Built σ = true

theorem AllBuilt.part {D : Decls} {τ σ : Ty} (h : AllBuilt D τ) (hp : PartOf D τ σ) :
    AllBuilt D σ := fun ρ hρ => h ρ (.of_part hp hρ)

theorem typed_length {D : Decls} : ∀ {fs : List (Name × Value)} {τs : List (Name × Ty)},
    FieldValuesHaveTypes D fs τs → fs.length = τs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (typed_length h)

mutual

/-- No value of a type nests less than the type's depth. -/
theorem within_nesting {D : Decls} (hD : NoMapName D) : ∀ {v τ}, ValueHasType D v τ →
    AllBuilt D τ → within D (nesting v) τ = true
  | _, _, .int _, _ | _, _, .float, _ | _, _, .str, _ | _, _, .bool, _ | _, _, .unit, _ => rfl
  | _, _, .list _, _ => rfl
  | _, _, .map _ _ _, _ => by rw [nesting_mapOf]; rfl
  | _, _, .record (R := R) (args := args) (r := r) hr hf, hb => by
    have hR : R ≠ mapName := by rintro rfl; rw [hD] at hr; cases hr
    simp only [nesting, hR, ite_false, within, hr, Option.any_some, List.all_eq_true]
    exact fields_within hD hf fun f hf => hb.part (.field hr hf)
  | _, _, .variant (C := C) (τs := τs) ht hl hp, hb => by
    have hm := mem_of_lookup hl
    simp only [nesting, within, ht, Option.any_some, List.any_eq_true]
    exact ⟨(C, τs), hm, List.all_eq_true.2
      (all_within hD hp fun σ hσ => hb.part (.payload ht hm hσ))⟩
  | _, _, .tuple hp, hb => by
    rw [nesting_tuple]
    exact List.all_eq_true.2 (all_within hD hp fun σ hσ => hb.part (.tuple hσ))
  | _, _, .set _, hb => absurd (hb _ .self) (by simp [Built])
  | _, τ, .closure h, hb => by cases h <;> exact absurd (hb _ .self) (by simp [Built])
  | _, τ, .function _ _ _ _ h, hb => by
    simp only [FnDecl.type, Ty.substTys, Ty.substRows] at h
    cases h <;> exact absurd (hb _ .self) (by simp [Built])

theorem all_within {D : Decls} (hD : NoMapName D) : ∀ {vs τs}, ValuesHaveTypes D vs τs →
    (∀ σ ∈ τs, AllBuilt D σ) → ∀ σ ∈ τs, within D (nestingAll vs) σ = true
  | _, _, .nil, _, _, h => absurd h List.not_mem_nil
  | _, _, .cons hv hs, hb, σ, h => by
    have h1 := within_nesting hD hv (hb _ List.mem_cons_self)
    have h2 := all_within hD hs fun ρ hρ => hb ρ (List.mem_cons_of_mem _ hρ)
    simp only [nestingAll]
    rcases List.mem_cons.1 h with rfl | h
    · exact within_mono (Nat.le_max_left _ _) h1
    · exact within_mono (Nat.le_max_right _ _) (h2 σ h)

theorem fields_within {D : Decls} (hD : NoMapName D) : ∀ {fs τs}, FieldValuesHaveTypes D fs τs →
    (∀ f ∈ τs, AllBuilt D f.2) → ∀ f ∈ τs, within D (nestingFields fs) f.2 = true
  | _, _, .nil, _, _, h => absurd h List.not_mem_nil
  | _, _, .cons hv hs, hb, σ, h => by
    have h1 := within_nesting hD hv (hb _ List.mem_cons_self)
    have h2 := fields_within hD hs fun ρ hρ => hb ρ (List.mem_cons_of_mem _ hρ)
    simp only [nestingFields]
    rcases List.mem_cons.1 h with rfl | h
    · exact within_mono (Nat.le_max_left _ _) h1
    · exact within_mono (Nat.le_max_right _ _) (h2 σ h)

end

mutual

/-- A minimal value nests no deeper than a value of its type can. -/
theorem Minimal.nesting_le {D : Decls} (hD : NoMapName D) : ∀ {τ v}, Minimal D τ v →
    ∀ {n}, within D n τ = true → nesting v ≤ n
  | _, _, .int, _, _ | _, _, .float, _, _ | _, _, .bool, _, _ | _, _, .str, _, _
  | _, _, .unit, _, _ | _, _, .list, _, _ => Nat.zero_le _
  | _, _, .map, _, _ => by rw [nesting_mapOf]; exact Nat.zero_le _
  | _, _, .tuple h, n, hw => by
    cases n with
    | zero => cases hw
    | succ n =>
      rw [nesting_tuple]
      exact Nat.succ_le_succ (h.nesting_le hD (List.all_eq_true.1 hw))
  | _, _, .record (R := R) (r := r) (args := args) hr h, n, hw => by
    have hR : R ≠ mapName := by rintro rfl; rw [hD] at hr; cases hr
    cases n with
    | zero => cases hw
    | succ n =>
      simp only [within, hr, Option.any_some, List.all_eq_true] at hw
      simp only [nesting, hR, ite_false]
      rw [nestingFields_zip _ _ (by rw [← h.length_eq, List.length_map, List.length_map])]
      refine Nat.succ_le_succ (h.nesting_le hD fun σ hσ => ?_)
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hσ
      exact hw f hf
  | _, _, .variant _ hd _ _ ha h, n, hw => by
    have h1 := hd.2 n hw
    have h2 := h.nesting_le hD (List.all_eq_true.1 ha)
    simp only [nesting]; omega

theorem MinimalAll.nesting_le {D : Decls} (hD : NoMapName D) : ∀ {τs vs}, MinimalAll D τs vs →
    ∀ {n}, (∀ τ ∈ τs, within D n τ = true) → nestingAll vs ≤ n
  | _, _, .nil, _, _ => Nat.zero_le _
  | _, _, .cons h hs, _, hw => Nat.max_le.2 ⟨h.nesting_le hD (hw _ List.mem_cons_self),
      hs.nesting_le hD fun τ hτ => hw τ (List.mem_cons_of_mem _ hτ)⟩

theorem MinimalAll.length_eq {D : Decls} : ∀ {τs vs}, MinimalAll D τs vs → τs.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length_eq

end

/-- **The depth of a type is the least nesting of its values, and the minimal value has it**
(tests.minimal-values). -/
theorem depth_least {D : Decls} (hn : NoMapName D) (hc : CtorNames D) {τ : Ty}
    (hb : AllBuilt D τ) {d : Nat} (hd : IsDepth D τ d) {v : Value} (hm : Minimal D τ v) :
    nesting v = d ∧ ∀ w, ValueHasType D w τ → d ≤ nesting w :=
  ⟨Nat.le_antisymm (hm.nesting_le hn hd.1) (hd.2 _ (within_nesting hn (hm.typed hc) hb)),
    fun _ hw => hd.2 _ (within_nesting hn hw hb)⟩

/-! ## Examples -/

/-- `type Tree = | Node(Tree, Tree) | Leaf(i64)`, and `type Loop = | Loop(Loop)`. -/
def trees : Decls where
  records := []
  variants := [
    { name := "Tree"
      ctors := [("Node", [.variant "Tree" [], .variant "Tree" []]), ("Leaf", [.int .i64])]
      typeParams := [] },
    { name := "Loop", ctors := [("Loop", [.variant "Loop" []])], typeParams := [] }]
  functions := []
  impls := []
  traits := []
  traitImpls := []
  effects := []

/-- A tree's minimal value is `Leaf(0)`, though `Node` comes first: it is the nearest variant. -/
example : Minimal trees (.variant "Tree" []) (.variant "Tree" "Leaf" [.int 0]) :=
  .variant (d := 0) (before := [_]) (after := []) rfl
    ⟨by decide, fun n h => by cases n with | zero => cases h | succ n => omega⟩ rfl
    (by intro c hc; rw [List.mem_singleton.1 hc]; decide) (by decide) (.cons .int .nil)

/-- `Loop` has no minimal value, at any depth: it has no value. -/
example : ∀ n, within trees n (.variant "Loop" []) = false := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (([.variant "Loop" []] : List Ty).all (within trees n) || false) = false
    simp [ih]

end Stilt.Recovery
