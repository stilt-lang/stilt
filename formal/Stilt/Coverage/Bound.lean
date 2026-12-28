import Stilt.Coverage.Binding

/-!
# Each name of a pattern stands for one part of the value

`matchOn_first` proves that a match without a guard binds what the first of the pattern's ways
does: the ways are the ones that a guard tries, in its order (patterns.guards).

`Binds` is the rule of or-patterns (patterns.or-patterns): every alternative binds the same
names, each at the same type. It asks nothing of the order in which an alternative writes its
names, so `(a, b) | (b, a)` binds `a` and `b`. The calculus's `PatFits` asks for one order, and
refuses that pattern: `PatFits.binds` proves that what it accepts, this rule does too.
`Binds.value` proves what the body of an arm relies on: whichever alternative matched, each name
stands for exactly one part of the value, and that part has the name's type.
-/

namespace Stilt.Coverage

/-! ## The first way -/

/-- The first answer of the products is the product of the first answers. -/
theorem head_product {α β γ : Type} (f : α → Option (List Value)) (g : β → Option (List Value))
    (k : α → β → γ) (h : γ → Option (List Value))
    (hk : ∀ a b, h (k a b) = (f a).bind fun us => (g b).map (us ++ ·)) (bs : List β) : ∀ as : List α,
    ((as.flatMap fun a => bs.map (k a)).filterMap h).head? =
      (as.filterMap f).head?.bind fun us => (bs.filterMap g).head?.map (us ++ ·)
  | [] => rfl
  | a :: as => by
    have ih := head_product f g k h hk bs as
    rw [List.flatMap_cons, List.filterMap_append, List.head?_append, ih, List.filterMap_map]
    have hc : h ∘ k a = fun b => (f a).bind fun us => (g b).map (us ++ ·) := funext (hk a)
    rw [hc]
    cases hf : f a with
    | none =>
      have : (bs.filterMap fun _ => (none : Option (List Value))) = [] := by simp
      simp only [Option.bind_none, this, List.head?_nil, Option.none_or, List.filterMap_cons_none hf]
    | some us =>
      have : (bs.filterMap fun b => (g b).map (us ++ ·)).head? = (bs.filterMap g).head?.map (us ++ ·) := by
        rw [← List.head?_map, List.map_filterMap]
      simp only [Option.bind_some, this, List.filterMap_cons_some hf, List.head?_cons]
      cases (bs.filterMap g).head? with
      | some _ => rfl
      | none => cases (as.filterMap f).head? <;> rfl

theorem matchOnAll_cons (p : Pattern) (ps : List Pattern) (v : Value) (vs : List Value) :
    matchOnAll (p :: ps) (v :: vs) = (p.matchOn v).bind fun us => (matchOnAll ps vs).map (us ++ ·) := by
  rw [matchOnAll]
  cases p.matchOn v <;> cases matchOnAll ps vs <;> rfl

theorem matchOnList_cons (p : Pattern) (ps : List Pattern) (r : ListRest) (v : Value) (vs : List Value) :
    matchOnList (p :: ps) r (v :: vs) =
      (p.matchOn v).bind fun us => (matchOnList ps r vs).map (us ++ ·) := by
  rw [matchOnList]
  cases p.matchOn v <;> cases matchOnList ps r vs <;> rfl

theorem matchOnFields_cons {f : Name} {fields : List (Name × Value)} {v : Value}
    (hf : fields.lookup f = some v) (p : Pattern) (fps : List (Name × Pattern)) :
    matchOnFields ((f, p) :: fps) fields =
      (p.matchOn v).bind fun us => (matchOnFields fps fields).map (us ++ ·) := by
  simp only [matchOnFields, hf]
  cases p.matchOn v <;> cases matchOnFields fps fields <;> rfl

theorem none_found {α β : Type} (l : List α) : l.findSome? (fun _ => (none : Option β)) = none := by
  simp

mutual

/-- **A match without a guard binds what the first of the pattern's ways does**
(patterns.guards). -/
theorem matchOn_first : ∀ (p : Pattern) (v : Value), p.matchOn v = (p.ways v).head?
  | .wild, _ | .bind _, _ => rfl
  | .const _ p, v => by
    simp only [Pattern.ways, Pattern.alternatives, List.filterMap_cons, List.filterMap_nil]
    cases Pattern.matchOn (.const _ p) v <;> rfl
  | .int _, v | .bool _, v | .str _, v | .unit, v => by
    simp only [Pattern.ways, Pattern.alternatives, List.filterMap_cons, List.filterMap_nil]
    split <;> simp_all
  | .or p q, v => by
    have hp := matchOn_first p v
    have hq := matchOn_first q v
    simp only [Pattern.ways] at hp hq
    simp only [Pattern.ways, Pattern.alternatives, List.filterMap_append, List.head?_append, ← hp, ← hq,
      Pattern.matchOn]
    cases p.matchOn v <;> rfl
  | .tuple ps, v => by
    simp only [Pattern.ways, Pattern.alternatives, List.filterMap_map]
    cases v with
    | record R fields => exact matchOnAll_first ps _
    | _ => simp [Function.comp_def, Pattern.matchOn, none_found]
  | .variant T C ps, v => by
    simp only [Pattern.ways, Pattern.alternatives, List.filterMap_map]
    cases v with
    | variant T' C' vs =>
      by_cases h : C = C'
      · simp only [Function.comp_def, Pattern.matchOn, h, ↓reduceIte]; exact matchOnAll_first ps _
      · simp [Function.comp_def, Pattern.matchOn, h, none_found]
    | _ => simp [Function.comp_def, Pattern.matchOn, none_found]
  | .record R fps, v => by
    simp only [Pattern.ways, Pattern.alternatives, List.filterMap_map]
    cases v with
    | record R' fields => exact matchOnFields_first fps _
    | _ => simp [Function.comp_def, Pattern.matchOn, none_found]
  | .list ps r, v => by
    simp only [Pattern.ways, Pattern.alternatives, List.filterMap_map]
    cases v with
    | list vs => exact matchOnList_first ps r _
    | _ => simp [Function.comp_def, Pattern.matchOn, none_found]

theorem matchOnAll_first : ∀ (ps : List Pattern) (vs : List Value),
    matchOnAll ps vs = ((patternsAlternatives ps).filterMap (matchOnAll · vs)).head?
  | [], vs => by cases vs <;> rfl
  | p :: ps, [] => by
    have : ∀ l : List (List Pattern), (∀ qs ∈ l, qs ≠ []) → l.filterMap (matchOnAll · []) = [] := by
      intro l hl
      refine List.filterMap_eq_nil_iff.2 fun qs hqs => ?_
      cases qs with
      | nil => exact absurd rfl (hl _ hqs)
      | cons _ _ => rfl
    rw [this _ fun qs hqs => by
      simp only [patternsAlternatives, List.mem_flatMap, List.mem_map] at hqs
      obtain ⟨_, _, _, _, rfl⟩ := hqs
      exact List.cons_ne_nil _ _]
    rfl
  | p :: ps, v :: vs => by
    rw [patternsAlternatives, head_product (·.matchOn v) (matchOnAll · vs) (· :: ·) _
      (fun q qs => matchOnAll_cons q qs v vs)]
    have hp := matchOn_first p v
    rw [Pattern.ways] at hp
    rw [← hp, ← matchOnAll_first ps vs, matchOnAll_cons]

theorem matchOnList_first : ∀ (ps : List Pattern) (r : ListRest) (vs : List Value),
    matchOnList ps r vs = ((patternsAlternatives ps).filterMap (matchOnList · r vs)).head?
  | [], r, vs => by cases r <;> cases vs <;> rfl
  | p :: ps, r, [] => by
    have : ∀ l : List (List Pattern), (∀ qs ∈ l, qs ≠ []) → l.filterMap (matchOnList · r []) = [] := by
      intro l hl
      refine List.filterMap_eq_nil_iff.2 fun qs hqs => ?_
      cases qs with
      | nil => exact absurd rfl (hl _ hqs)
      | cons _ _ => cases r <;> rfl
    rw [this _ fun qs hqs => by
      simp only [patternsAlternatives, List.mem_flatMap, List.mem_map] at hqs
      obtain ⟨_, _, _, _, rfl⟩ := hqs
      exact List.cons_ne_nil _ _]
    cases r <;> rfl
  | p :: ps, r, v :: vs => by
    rw [patternsAlternatives, head_product (·.matchOn v) (matchOnList · r vs) (· :: ·) _
      (fun q qs => matchOnList_cons q qs r v vs)]
    have hp := matchOn_first p v
    rw [Pattern.ways] at hp
    rw [← hp, ← matchOnList_first ps r vs, matchOnList_cons]

theorem matchOnFields_first : ∀ (fps : List (Name × Pattern)) (fields : List (Name × Value)),
    matchOnFields fps fields = ((fieldPatternsAlternatives fps).filterMap (matchOnFields · fields)).head?
  | [], _ => rfl
  | (f, p) :: fps, fields => by
    cases hf : fields.lookup f with
    | none =>
      have : (fieldPatternsAlternatives ((f, p) :: fps)).filterMap (matchOnFields · fields) = [] := by
        refine List.filterMap_eq_nil_iff.2 fun qs hqs => ?_
        simp only [fieldPatternsAlternatives, List.mem_flatMap, List.mem_map] at hqs
        obtain ⟨_, _, _, _, rfl⟩ := hqs
        simp only [matchOnFields, hf]
      rw [this]
      simp only [matchOnFields, hf, List.head?_nil]
    | some v =>
      rw [fieldPatternsAlternatives, head_product (·.matchOn v) (matchOnFields · fields)
        (fun q qs => (f, q) :: qs) _ (fun q qs => matchOnFields_cons hf q qs)]
      have hp := matchOn_first p v
      rw [Pattern.ways] at hp
      rw [← hp, ← matchOnFields_first fps fields, matchOnFields_cons hf]

end

/-! ## Names and types -/

variable {D : Decls}

/-- **Every alternative of a pattern binds the names of `Γ`, each once and at its type in `Γ`**
(patterns.or-patterns, names.unique-names), whatever the order in which it writes them. -/
def Binds (D : Decls) (p : Pattern) (τ : Ty) (Γ : List (Name × Ty)) : Prop :=
  ∀ q ∈ p.alternatives, ∃ σs, PatFits D q τ σs ∧ q.binders.Nodup ∧
    ∀ x, (q.binders.zip σs).lookup x = Γ.lookup x

/-- What the calculus accepts, the rule does, with the names that the calculus gives the arm. -/
theorem _root_.Stilt.PatFits.binds {p : Pattern} {τ : Ty} {σs : List Ty} (h : PatFits D p τ σs)
    (hn : p.binders.Nodup) : Binds D p τ (p.binders.zip σs) := fun q hq => by
  obtain ⟨h', hb⟩ := h.alternative q hq
  exact ⟨σs, h', hb ▸ hn, fun _ => by rw [hb]⟩

theorem lookup_three {β γ δ : Type} (P : β → δ → Prop) : ∀ {places : List (Name × β)} {us : List γ}
    {σs : List δ} (R : β → γ → Prop) (S : γ → δ → Prop), (places.map Prod.fst).Nodup →
    places.length = us.length → us.length = σs.length → (∀ x ∈ (places.map Prod.snd).zip us, R x.1 x.2) →
    (∀ x ∈ us.zip σs, S x.1 x.2) → (∀ b g d, R b g → S g d → P b d) → ∀ {x : Name} {σ : δ},
    ((places.map Prod.fst).zip σs).lookup x = some σ →
      ∃ π u, places.filter (·.1 == x) = [(x, π)] ∧ ((places.map Prod.fst).zip us).lookup x = some u ∧
        R π u ∧ S u σ
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _, _, _, _, _, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _, _, _ => nomatch h
  | (y, π) :: places, u :: us, σ' :: σs, R, S, hn, hl, hl', hr, hs, hP, x, σ, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h ⊢
    by_cases he : x = y
    · subst he
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      refine ⟨π, u, ?_, by simp, hr (π, u) (by simp), hs (u, σ') (by simp)⟩
      rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
      intro a ha hx
      exact hn.1 (beq_iff_eq.1 hx ▸ List.mem_map.2 ⟨a, ha, rfl⟩)
    · rw [beq_false_of_ne he] at h
      obtain ⟨π', u', h₁, h₂, h₃⟩ := lookup_three P R S hn.2 (by simpa using hl) (by simpa using hl')
        (fun a ha => hr a (by simp [ha])) (fun a ha => hs a (by simp [ha])) hP h
      refine ⟨π', u', ?_, by rw [beq_false_of_ne he]; exact h₂, h₃⟩
      rw [List.filter_cons_of_neg (by simp [Ne.symm he]), h₁]

mutual

/-- An alternative of a pattern has no alternative but itself. -/
theorem alternatives_self : ∀ (p : Pattern), ∀ q ∈ p.alternatives, q.alternatives = [q]
  | .wild, _, h | .bind _, _, h | .const _ _, _, h | .int _, _, h | .bool _, _, h | .str _, _, h
  | .unit, _, h => by cases List.mem_singleton.1 h; rfl
  | .or p q, a, h => (List.mem_append.1 h).elim (alternatives_self p a) (alternatives_self q a)
  | .tuple ps, _, h | .variant _ _ ps, _, h | .list ps _, _, h => by
    obtain ⟨qs, hq, rfl⟩ := List.mem_map.1 h
    simp only [Pattern.alternatives, patternsAlternatives_self ps qs hq, List.map_cons, List.map_nil]
  | .record _ fps, _, h => by
    obtain ⟨qs, hq, rfl⟩ := List.mem_map.1 h
    simp only [Pattern.alternatives, fieldPatternsAlternatives_self fps qs hq, List.map_cons, List.map_nil]

theorem patternsAlternatives_self : ∀ (ps : List Pattern), ∀ qs ∈ patternsAlternatives ps,
    patternsAlternatives qs = [qs]
  | [], _, h => by cases List.mem_singleton.1 h; rfl
  | p :: ps, _, h => by
    simp only [patternsAlternatives, List.mem_flatMap, List.mem_map] at h
    obtain ⟨q, hq, qs, hqs, rfl⟩ := h
    simp [patternsAlternatives, alternatives_self p q hq, patternsAlternatives_self ps qs hqs]

theorem fieldPatternsAlternatives_self : ∀ (fps : List (Name × Pattern)),
    ∀ qs ∈ fieldPatternsAlternatives fps, fieldPatternsAlternatives qs = [qs]
  | [], _, h => by cases List.mem_singleton.1 h; rfl
  | (_, p) :: fps, _, h => by
    simp only [fieldPatternsAlternatives, List.mem_flatMap, List.mem_map] at h
    obtain ⟨q, hq, qs, hqs, rfl⟩ := h
    simp [fieldPatternsAlternatives, alternatives_self p q hq, fieldPatternsAlternatives_self fps qs hqs]

end

theorem ValuesAt.zip {η : REnv} : ∀ {us : List Value} {σs : List Ty}, ValuesAt D η us σs →
    ∀ x ∈ us.zip σs, Value.Typed D x.1 (x.2.close η)
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons h hs, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h
    · exact ValuesAt.zip hs x hx

/-- **Each name of a pattern stands for exactly one part of the value matched, the one at the
name's place, and that part has the name's type**, in every way that the pattern matches
(patterns.or-patterns, patterns.bindings-are-copies). -/
theorem Binds.value (hD : D.WellFormed) {p : Pattern} {τ : Ty} {Γ : List (Name × Ty)} (h : Binds D p τ Γ)
    {η : REnv} {v : Value} {us : List Value} (hv : Value.Typed D v (τ.close η)) (hm : us ∈ p.ways v) :
    ∃ q ∈ p.alternatives, q.matchOn v = some us ∧ ∀ x σ, Γ.lookup x = some σ →
      ∃ π u, q.places.filter (·.1 == x) = [(x, π)] ∧ (q.binders.zip us).lookup x = some u ∧
        partAt π v = some u ∧ Value.Typed D u (σ.close η) := by
  obtain ⟨q, hq, hu⟩ := Pattern.mem_ways hm
  obtain ⟨σs, hf, hn, hΓ⟩ := h q hq
  refine ⟨q, hq, hu, fun x σ hx => ?_⟩
  obtain ⟨q', hq', hp⟩ := matchOn_places q hu
  rw [alternatives_self p q hq, List.mem_singleton] at hq'
  subst hq'
  have hb := hf.bound hD hv hu
  have hl := congrArg List.length hp
  simp only [List.length_map] at hl
  rw [← places_names] at hn hΓ ⊢
  exact lookup_three (fun _ _ => True) (fun π u => partAt π v = some u) (fun u σ => Value.Typed D u (σ.close η))
    hn hl hb.length (fun a ha => by
      have : ∀ {l : List (Name × List Part)} {us : List Value}, AtPlaces v l us →
          ∀ a ∈ (l.map Prod.snd).zip us, partAt a.1 v = some a.2 := by
        intro l
        induction l with
        | nil => intro _ _ a ha; exact nomatch ha
        | cons b l ih =>
          intro us h a ha
          cases us with
          | nil => exact nomatch h
          | cons u us =>
            simp only [AtPlaces, List.map_cons, List.cons.injEq] at h
            rcases List.mem_cons.1 ha with rfl | ha
            · exact h.1
            · exact ih h.2 a ha
      exact this hp a ha)
    (ValuesAt.zip hb) (fun _ _ _ _ _ => trivial) (by rw [hΓ]; exact hx)

/-- `(a, b) | (b, a)` binds `a` and `b`, which the calculus's rule refuses. -/
example : Binds D (.or (.tuple [.bind "a", .bind "b"]) (.tuple [.bind "b", .bind "a"]))
    (.tuple [.bool, .bool]) [("a", .bool), ("b", .bool)] := by
  intro q hq
  have hf : ∀ x y : Name, PatFits D (.tuple [.bind x, .bind y]) (.tuple [.bool, .bool]) [.bool, .bool] :=
    fun _ _ => .tuple (.cons (σs := [_]) .bind (.cons (σs := [_]) .bind .nil))
  rcases List.mem_append.1 hq with hq | hq <;> cases List.mem_singleton.1 hq <;>
    refine ⟨_, hf _ _, by decide, fun x => ?_⟩
  · rfl
  · simp only [Pattern.binders, patternsBinders, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.lookup_cons, List.lookup_nil]
    by_cases hb : x = "b" <;> by_cases ha : x = "a" <;> simp_all [beq_false_of_ne]

/-- `(a, _) | (_, b)` doesn't: its alternatives bind different names (E0217). -/
example (Γ : List (Name × Ty)) : ¬ Binds D (.or (.tuple [.bind "a", .wild]) (.tuple [.wild, .bind "b"]))
    (.tuple [.bool, .bool]) Γ := by
  intro h
  obtain ⟨_, h₁, -, e₁⟩ := h (.tuple [.bind "a", .wild]) (List.mem_cons_self)
  obtain ⟨_, h₂, -, e₂⟩ := h (.tuple [.wild, .bind "b"]) (List.mem_cons_of_mem _ List.mem_cons_self)
  cases h₁ with | tuple h₁ => cases h₁ with | cons h h₁ => cases h; cases h₁ with | cons h h₁ =>
  cases h; cases h₁
  cases h₂ with | tuple h₂ => cases h₂ with | cons h h₂ => cases h; cases h₂ with | cons h h₂ =>
  cases h; cases h₂
  have := (e₁ "a").trans (e₂ "a").symm
  simp [Pattern.binders, patternsBinders, List.lookup_cons, show ("a" == "b") = false from by decide] at this

/-- Nor does `(a, 0) | (_, a)` on a tuple of a `bool` and an `i64`: `a` would have two types
(E0311). -/
example (Γ : List (Name × Ty)) : ¬ Binds D (.or (.tuple [.bind "a", .int 0]) (.tuple [.wild, .bind "a"]))
    (.tuple [.bool, .int .i64]) Γ := by
  intro h
  obtain ⟨_, h₁, -, e₁⟩ := h (.tuple [.bind "a", .int 0]) (List.mem_cons_self)
  obtain ⟨_, h₂, -, e₂⟩ := h (.tuple [.wild, .bind "a"]) (List.mem_cons_of_mem _ List.mem_cons_self)
  cases h₁ with | tuple h₁ => cases h₁ with | cons h h₁ => cases h; cases h₁ with | cons h h₁ =>
  cases h; cases h₁
  cases h₂ with | tuple h₂ => cases h₂ with | cons h h₂ => cases h; cases h₂ with | cons h h₂ =>
  cases h; cases h₂
  have := (e₁ "a").trans (e₂ "a").symm
  simp [Pattern.binders, patternsBinders] at this

end Stilt.Coverage
