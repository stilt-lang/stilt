import Stilt.Counts.Translate.Rep

/-!
# The parts of a value

`Rep.part`: a value that has a part has it at the same place of the node that stands for it, and a
write to the part is a write there. Reads, writes and patterns rest on it.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {D : Known} {σ φ τ : Ty} {v a : Value} {u : Val} {n : Int64} {f C : Name} {k : Nat}
  {ws : List Val} {vs : List Value} {τs : List Ty} {R : List Val} {r : Nat}

theorem getD_eq (h : k < ws.length) : ws[k]? = some (ws.getD k default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- An index that is in a list is in the node that stands for it. -/
theorem elem_slot (h : elemAt? vs n.toInt = some v) (hl : vs.length = ws.length) :
    slot? n ws.length = some n.toInt.toNat ∧ vs[n.toInt.toNat]? = some v ∧
      n.toInt.toNat < ws.length := by
  unfold elemAt? at h
  split at h
  · rename_i h0
    have hi := (List.getElem?_eq_some_iff.1 h).1
    refine ⟨?_, h, hl ▸ hi⟩
    unfold slot?
    rw [ite_eq_left ⟨h0, by omega⟩]
  · cases h

/-- An index that isn't in a list isn't in the node that stands for it. -/
theorem no_slot (h : elemAt? vs n.toInt = none) (hl : vs.length = ws.length) :
    slot? n ws.length = none := by
  unfold elemAt? at h
  unfold slot?
  refine ite_eq_right fun hn => ?_
  rw [ite_eq_left hn.1] at h
  have := List.getElem?_eq_none_iff.1 h
  omega

/-- A position of a type is one of an `i64`. -/
theorem slot_ofNat {m : Nat} (hk : k < most) (hm : k < m) : slot? (.ofNat k) m = some k := by
  have hn : (Int64.ofNat k).toInt = k := Int64.toInt_ofNat_of_lt (by unfold most at hk; omega)
  unfold slot?
  rw [hn, ite_eq_left ⟨by omega, by omega⟩]; rfl

/-! ## Fields by their positions -/

/-- The field of a name is at the name's first position. -/
theorem lookup_findIdx {β : Type} : ∀ {l : List (Name × β)} {k : Nat},
    l.findIdx? (·.1 == f) = some k → ∃ b, l[k]? = some (f, b) ∧ l.lookup f = some b ∧
      ∀ b', assocSet l f b' = l.set k (f, b')
  | [], _, h => by simp at h
  | (g, b) :: l, k, h => by
    rw [List.findIdx?_cons] at h
    by_cases he : g = f
    · subst he
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨b, rfl, by simp, fun b' => by simp [assocSet]⟩
    · have hne : (g == f) = false := by simp [he]
      simp only [hne, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨b₁, h₁, h₂, h₃⟩ := lookup_findIdx hj
      refine ⟨b₁, by simpa using h₁, (lookup_cons_ne fun h => he h.symm).trans h₂, fun b' => ?_⟩
      rw [assocSet, ite_eq_right fun h => he h.symm, List.set_cons_succ, h₃ b']

/-- Fields with the same names are found at the same positions. -/
theorem findIdx_names {β γ : Type} : ∀ {l : List (Name × β)} {l' : List (Name × γ)},
    l.map (·.1) = l'.map (·.1) → l.findIdx? (·.1 == f) = l'.findIdx? (·.1 == f)
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.findIdx?_cons, List.findIdx?_cons, h.1, findIdx_names h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem fieldAt_inv (h : fieldAt D σ f = some (k, φ)) : ∃ N ts, fieldsOf D σ = some (N, ts) ∧
    ts.findIdx? (·.1 == f) = some k ∧ (ts.map (·.2))[k]? = some φ ∧ k < most := by
  simp only [fieldAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, ensure_some,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨N, ts, h₁, k', h₂, g, τ, h₃, h₄, rfl, rfl⟩ := h
  exact ⟨N, ts, h₁, h₂, by rw [List.getElem?_map, h₃]; rfl, h₄⟩

/-! ## Reads and writes of a part -/

/-- A step into a value of the type `σ` reaches a part of the type `φ`, at the position `n`. -/
inductive Elem (D : Known) : Ty → Step → Int64 → Ty → Prop
  | field {σ φ : Ty} {f : Name} {k : Nat} (h : fieldAt D σ f = some (k, φ)) :
      Elem D σ (.field f) (.ofNat k) φ
  | index {φ : Ty} (n : Int64) : Elem D (.list φ) (.index n.toInt) n φ

/-- **A part** of a value is at its position in the node that stands for the value, or there is none
at that position in either. Its value may be replaced in both. -/
theorem Rep.part {s : Step} (h : Rep D σ v u) (he : Elem D σ s n φ) : ∃ ws, u = .node ws ∧
    ((slot? n ws.length = none ∧ (∀ p, v.get (s :: p) = .error (.panic .bounds)) ∧
        ∀ p b, v.set (s :: p) b = .error (.panic .bounds)) ∨
      ∃ k a, ∃ g : Value → Value, slot? n ws.length = some k ∧ k < ws.length ∧
        Rep D φ a (ws.getD k default) ∧ (∀ p, v.get (s :: p) = a.get p) ∧
        (∀ p b, v.set (s :: p) b = g <$> a.set p b) ∧
        ∀ b w, Rep D φ b w → Rep D σ (g b) (.node (ws.set k w))) := by
  cases he with
  | index n =>
    cases h with
    | record hd => simp [fieldsOf] at hd
    | @list _ vs ws hl hs =>
      refine ⟨ws, rfl, ?_⟩
      cases he : elemAt? vs n.toInt with
      | none =>
        exact .inl ⟨no_slot he hl, fun p => by simp only [Value.get, he],
          fun p b => by simp only [Value.set, he]⟩
      | some a =>
        obtain ⟨hk, ha, hlt⟩ := elem_slot he hl
        refine .inr ⟨_, a, _, hk, hlt, hs _ _ _ ha (getD_eq hlt),
          fun p => by simp only [Value.get, he], fun p b => by simp only [Value.set, he]; rfl,
          fun b w hb => .list (by simp [hl]) fun i x y hx hy => ?_⟩
        by_cases hik : n.toInt.toNat = i
        · subst hik
          rw [List.getElem?_set_self (hl ▸ hlt)] at hx
          rw [List.getElem?_set_self hlt] at hy
          cases hx; cases hy; exact hb
        · rw [List.getElem?_set_ne hik] at hx hy
          exact hs i x y hx hy
  | @field _ _ f k hf =>
    obtain ⟨N, ts, h₁, h₂, h₃, h₄⟩ := fieldAt_inv hf
    cases h with
    | @record _ N' ts' fs ws hd hn hl hs =>
      rw [h₁] at hd; cases hd
      obtain ⟨a, ha, hlk, hset⟩ := lookup_findIdx ((findIdx_names hn).trans h₂)
      have hlt : k < ws.length := hl ▸ (List.getElem?_eq_some_iff.1 ha).1
      have ha' : (fs.map (·.2))[k]? = some a := by rw [List.getElem?_map, ha]; rfl
      refine ⟨ws, rfl, .inr ⟨k, a, fun b => .record N (fs.set k (f, b)), slot_ofNat h₄ hlt, hlt,
        hs _ _ _ _ h₃ ha' (getD_eq hlt), fun p => by simp only [Value.get, hlk],
        fun p b => by simp only [Value.set, hlk, hset], fun b w hb => ?_⟩⟩
      refine .record h₁ ?_ (by simp [hl]) fun i τ x y ht hx hy => ?_
      · rw [← hn, List.map_set]
        refine List.ext_getElem? fun i => ?_
        by_cases hik : k = i
        · subst hik
          rw [List.getElem?_set_self (by simp [hl, hlt]), List.getElem?_map, ha]; rfl
        · rw [List.getElem?_set_ne hik]
      · rw [List.map_set] at hx
        by_cases hik : k = i
        · subst hik
          rw [List.getElem?_set_self (by simp [hl, hlt])] at hx
          rw [List.getElem?_set_self hlt] at hy
          rw [h₃] at ht
          cases hx; cases hy; cases ht; exact hb
        · rw [List.getElem?_set_ne hik] at hx hy
          exact hs i τ x y ht hx hy
    | int | str | bool | unit | list | variant | fn => simp [fieldsOf] at h₁

/-! ## Values of each form -/

theorem Rep.ints_inv {k : IntTy} (h : Rep D (.int k) v u) :
    ∃ n, k.Contains n ∧ v = .int n ∧ u = .num (.ofInt n) := by
  cases h with
  | int h => exact ⟨_, h, rfl, rfl⟩
  | record hd => simp [fieldsOf] at hd

theorem Rep.int_inv (h : Rep D .i64 v u) : ∃ n : Int64, v = .int n.toInt ∧ u = .num n := by
  obtain ⟨n, hn, rfl, rfl⟩ := h.ints_inv
  exact ⟨.ofInt n, by rw [← Coverage.wrap_self (contains_toInt _), wrap_ofInt hn], rfl⟩

theorem Rep.str_inv (h : Rep D .str v u) : ∃ s, v = .str s ∧ u = (Tree.node (bytes s)).val := by
  cases h with
  | str s => exact ⟨s, rfl, rfl⟩
  | record hd => simp [fieldsOf] at hd

theorem Rep.bool_inv (h : Rep D .bool v u) :
    ∃ b : Bool, v = .bool b ∧ u = .num (if b then 1 else 0) := by
  cases h with
  | bool b => exact ⟨b, rfl, rfl⟩
  | record hd => simp [fieldsOf] at hd

theorem Rep.unit_inv (h : Rep D .unit v u) : v = .unit ∧ u = .num 0 := by
  cases h with
  | unit => exact ⟨rfl, rfl⟩
  | record hd => simp [fieldsOf] at hd

theorem Rep.list_inv (h : Rep D (.list τ) v u) : ∃ vs ws, v = .list vs ∧ u = .node ws ∧
    vs.length = ws.length ∧ ∀ (i : Nat) v w, vs[i]? = some v → ws[i]? = some w → Rep D τ v w := by
  cases h with
  | list hl h => exact ⟨_, _, rfl, rfl, hl, h⟩
  | record hd => simp [fieldsOf] at hd

theorem Rep.record_inv {N : Name} {ts : List (Name × Ty)} (h : Rep D σ v u)
    (hd : fieldsOf D σ = some (N, ts)) : ∃ fs ws, v = .record N fs ∧ u = .node ws ∧
      fs.map (·.1) = ts.map (·.1) ∧ fs.length = ws.length ∧ ∀ (i : Nat) τ v w,
        (ts.map (·.2))[i]? = some τ → (fs.map (·.2))[i]? = some v → ws[i]? = some w →
          Rep D τ v w := by
  cases h with
  | record hd' hn hl h => rw [hd] at hd'; cases hd'; exact ⟨_, _, rfl, rfl, hn, hl, h⟩
  | _ => simp [fieldsOf] at hd

theorem Rep.fn_inv {ps : List (Mode × Ty)} {ρ : Row} (h : Rep D (.fn ps τ ρ) v u) :
    ∃ k L vs ws, Called D k L v vs ∧ L.params.map Param.sig = ps ∧ L.result = τ ∧
      u = .node (.num (.ofNat (k + 1)) :: ws) ∧ k + 1 < most ∧ vs.length = L.caps.length ∧
      vs.length < most ∧ vs.length = ws.length ∧ ∀ (i : Nat) τ v w,
        (L.caps.map (·.2))[i]? = some τ → vs[i]? = some v → ws[i]? = some w → Rep D τ v w := by
  cases h with
  | fn hv hm hc hs hl h => exact ⟨_, _, _, _, hv, rfl, rfl, rfl, hm, hc, hs, hl, h⟩
  | record hd => simp [fieldsOf] at hd

/-! ## Values in consecutive registers -/

/-- The values are in the registers from `r` on, at the types `τs`. -/
def Holds (D : Known) (r : Nat) (τs : List Ty) (vs : List Value) (R : List Val) : Prop :=
  vs.length = τs.length ∧
    ∀ (i : Nat) τ v, τs[i]? = some τ → vs[i]? = some v → Rep D τ v (look R (r + i))

theorem Holds.nil : Holds D r [] [] R := ⟨rfl, fun i _ _ h => by simp at h⟩

theorem Holds.cons (hv : Rep D τ v (look R r)) (h : Holds D (r + 1) τs vs R) :
    Holds D r (τ :: τs) (v :: vs) R := by
  refine ⟨by simp [h.1], fun i τ' v' ht hv' => ?_⟩
  cases i with
  | zero => cases ht; cases hv'; exact hv
  | succ i =>
    have := h.2 i τ' v' (by simpa using ht) (by simpa using hv')
    rwa [show r + 1 + i = r + (i + 1) by omega] at this

theorem Holds.uncons (h : Holds D r (τ :: τs) vs R) : ∃ v vs', vs = v :: vs' ∧
    Rep D τ v (look R r) ∧ Holds D (r + 1) τs vs' R := by
  obtain ⟨hl, hs⟩ := h
  cases vs with
  | nil => simp at hl
  | cons v vs =>
    refine ⟨v, vs, rfl, hs 0 _ _ rfl rfl, by simpa using hl, fun i τ' v' ht hv => ?_⟩
    have := hs (i + 1) τ' v' (by simpa using ht) (by simpa using hv)
    rwa [show r + (i + 1) = r + 1 + i by omega] at this

theorem Holds.nil_inv (h : Holds D r [] vs R) : vs = [] := List.eq_nil_of_length_eq_zero h.1

theorem Holds.same {R' : List Val} (h : Holds D r τs vs R)
    (hs : ∀ y, r ≤ y → y < r + τs.length → look R' y = look R y) : Holds D r τs vs R' :=
  ⟨h.1, fun i τ v ht hv => by
    rw [hs _ (Nat.le_add_right ..) (Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 ht).1 _)]
    exact h.2 i τ v ht hv⟩

theorem Holds.append {τs' : List Ty} {vs' : List Value} (h : Holds D r τs vs R)
    (h' : Holds D (r + τs.length) τs' vs' R) : Holds D r (τs ++ τs') (vs ++ vs') R := by
  refine ⟨by simp [h.1, h'.1], fun i τ v ht hv => ?_⟩
  by_cases hi : i < τs.length
  · rw [List.getElem?_append_left hi] at ht
    rw [List.getElem?_append_left (h.1 ▸ hi)] at hv
    exact h.2 i τ v ht hv
  · rw [List.getElem?_append_right (by omega)] at ht
    rw [List.getElem?_append_right (by have := h.1; omega), h.1] at hv
    have := h'.2 _ τ v ht hv
    rwa [show r + τs.length + (i - τs.length) = r + i by omega] at this

/-- The registers of the values, as the parts of a node. -/
theorem Holds.items (h : Holds D r τs vs R) (i : Nat) (τ : Ty) (v : Value) (u : Val)
    (ht : τs[i]? = some τ) (hv : vs[i]? = some v)
    (hu : ((List.range' r τs.length).map (look R))[i]? = some u) : Rep D τ v u := by
  have hi : i < τs.length := (List.getElem?_eq_some_iff.1 ht).1
  rw [List.getElem?_map, List.getElem?_range' hi] at hu
  simp only [Nat.one_mul, Option.map_some, Option.some.injEq] at hu
  exact hu ▸ h.2 i τ v ht hv

end Translate

end Counts

end Stilt
