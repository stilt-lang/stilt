import Stilt.Staging.FillNames

/-!
# Hygiene at one name

A quote may bind a name of the user's on purpose, by splicing it as a binding
(macros.tokens-and-code). `fill_free` asks that a template binds no such name. `fill_free_at` asks it
of one name only: a name that the template doesn't bind is free in the expansion exactly when the
template or a fragment that it uses has it, whatever else the template binds. And `fill_holes` says
that no hole is left in an expansion.
-/

namespace Stilt.Staging

variable {ρ ρ' : Fragments} {x : Name}

/-- `ρ` and `ρ'` fill the same holes, with fragments that use `x` alike. -/
def Alike (ρ ρ' : Fragments) (x : Name) : Prop :=
  ∀ y, (ρ.lookup y).map (·.free x) = (ρ'.lookup y).map (·.free x)

mutual

/-- Whether filled code uses `x` depends on its fragments only by whether each uses `x`. -/
theorem fill_same (h : Alike ρ ρ' x) : ∀ t : Expr, (fill ρ t).free x = (fill ρ' t).free x
  | .var y => by
    have := h y
    simp only [fill]
    cases hy : ρ.lookup y <;> cases hy' : ρ'.lookup y <;> rw [hy, hy'] at this
    · cases this
    · cases this
    · exact Option.some.inj this
  | .move _ | .form _ _ | .held .. | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method .. => rfl
  | .record _ _ fs => fieldsFill_same h fs
  | .variant _ _ _ es | .list _ es | .op _ es | .view es => allFill_same h es
  | .field e _ | .raise e | .try e | .return e | .loop e | .perform _ e => fill_same h e
  | .index a b | .seq a b | .while a b | .withH _ _ a b | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b
  | .tryCatch a _ _ b _ => by simp only [fill, Expr.free, fill_same h a, fill_same h b]
  | .closure _ _ _ b => by simp only [fill, Expr.free, fill_same h b]
  | .call f args _ => by simp only [fill, Expr.free, fill_same h f, argsFill_same h args]
  | .assign ⟨_, path⟩ e => by simp only [fill, Expr.free, pathFill_same h path, fill_same h e]
  | .if c _ a b => by simp only [fill, Expr.free, fill_same h c, fill_same h a, fill_same h b]
  | .match e _ arms => by simp only [fill, Expr.free, fill_same h e, armsFill_same h arms]

theorem allFill_same (h : Alike ρ ρ' x) : ∀ es : List Expr, exprsFree x (fillAll ρ es) = exprsFree x (fillAll ρ' es)
  | [] => rfl
  | e :: es => by simp only [fillAll, exprsFree, fill_same h e, allFill_same h es]

theorem fieldsFill_same (h : Alike ρ ρ' x) : ∀ fs : List (Name × Expr), fieldsFree x (fillFields ρ fs) = fieldsFree x (fillFields ρ' fs)
  | [] => rfl
  | (_, e) :: fs => by simp only [fillFields, fieldsFree, fill_same h e, fieldsFill_same h fs]

theorem argsFill_same (h : Alike ρ ρ' x) : ∀ args : List Arg, argsFree x (fillArgs ρ args) = argsFree x (fillArgs ρ' args)
  | [] => rfl
  | .value e :: args => by simp only [fillArgs, argsFree, fill_same h e, argsFill_same h args]
  | .inout ⟨_, path⟩ :: args => by simp only [fillArgs, argsFree, pathFill_same h path, argsFill_same h args]

theorem pathFill_same (h : Alike ρ ρ' x) : ∀ path : List Projection, pathFree x (fillPath ρ path) = pathFree x (fillPath ρ' path)
  | [] => rfl
  | .field _ :: path => pathFill_same h path
  | .index i :: path => by simp only [fillPath, pathFree, fill_same h i, pathFill_same h path]

theorem armsFill_same (h : Alike ρ ρ' x) : ∀ arms : List Stilt.Arm, armsFree x (fillArms ρ arms) = armsFree x (fillArms ρ' arms)
  | [] => rfl
  | ⟨_, _, none, b⟩ :: arms => by simp only [fillArms, fillGuard, armsFree, fill_same h b, armsFill_same h arms]
  | ⟨_, _, some g, b⟩ :: arms => by
    simp only [fillArms, fillGuard, armsFree, guardFree, fill_same h g, fill_same h b, armsFill_same h arms]

end

/-- The fragments `ρ`, of which only the use of `x` is kept. -/
def only (x : Name) (ρ : Fragments) : Fragments :=
  ρ.map fun p => (p.1, if p.2.free x then .var x else .unit)

theorem only_alike : ∀ ρ : Fragments, Alike ρ (only x ρ) x
  | [] => fun _ => rfl
  | (z, e) :: ρ => fun y => by
    have ih := only_alike ρ y
    unfold only at ih ⊢
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    cases y == z with
    | false => exact ih
    | true => cases he : e.free x <;> simp [he, Expr.free]

/-- The holes `hs`, each standing for an expression that uses no name. -/
def blank (hs : List Name) : Fragments := hs.map (·, .unit)

theorem blank_lookup {hs : List Name} {x : Name} : (blank hs).lookup x = if x ∈ hs then some .unit else none := by
  induction hs with
  | nil => simp [blank]
  | cons h hs ih =>
    unfold blank at ih ⊢
    rw [List.map_cons, List.lookup_cons, ih]
    by_cases hx : x = h
    · simp [hx]
    · rw [beq_false_of_ne hx]; simp [hx]

theorem none_map {f : Expr → Expr} (y : Name) : ∀ ρ : Fragments,
    ((ρ.map fun p => (p.1, f p.2)).lookup y).isNone = (ρ.lookup y).isNone
  | [] => rfl
  | (z, e) :: ρ => by
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    cases y == z with
    | false => exact none_map y ρ
    | true => rfl

theorem blank_fst (ρ : Fragments) : blank (ρ.map Prod.fst) = ρ.map fun p => (p.1, .unit) := by
  simp [blank]

theorem only_none (y : Name) : ((only x ρ).lookup y).isNone = ((blank (ρ.map Prod.fst)).lookup y).isNone := by
  rw [blank_fst, only, none_map (f := fun e => if e.free x then .var x else .unit), none_map (f := fun _ => .unit)]

theorem only_own {y : Name} (h : own (blank (ρ.map Prod.fst)) y = true) (hy : x ≠ y) :
    own (only x ρ) y = true := by
  rw [blank_fst] at h
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := List.all_eq_true.1 h _ (List.mem_map.2 ⟨q, hq, rfl⟩)
  cases q.2.free x <;> simp_all [Expr.free]

theorem only_unused {P : Name → Bool} (h : ((blank (ρ.map Prod.fst)).all fun p => !P p.1) = true) :
    ((only x ρ).all fun p => !P p.1) = true := by
  rw [blank_fst] at h
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact List.all_eq_true.1 h (q.1, .unit) (List.mem_map.2 ⟨q, hq, rfl⟩)

local macro "at_x" h:ident hb:ident : tactic =>
  `(tactic| (simp only [hygienic, allHygienic, fieldsHygienic, argsHygienic, pathHygienic, armsHygienic,
      guardHygienic, Bool.and_eq_true] at $h:ident
             simp only [hygienic, allHygienic, fieldsHygienic, argsHygienic, pathHygienic, armsHygienic,
      guardHygienic, Bool.and_eq_true]
             simp only [binds, allBinds, fieldsBinds, argsBinds, pathBinds, armsBinds, guardBinds,
      List.mem_append, List.mem_cons, not_or] at $hb:ident))

mutual

/-- A template whose holes are no binder of it, and which doesn't bind `x`, captures no use of
`x`. -/
theorem hygienic_only : ∀ t : Expr, hygienic (blank (ρ.map Prod.fst)) t = true → x ∉ binds t →
    hygienic (only x ρ) t = true
  | .var _, _, _ | .int _, _, _ | .bool _, _, _ | .unit, _, _ | .break, _, _ | .continue, _, _
  | .fnRef .., _, _ | .method .., _, _ => rfl
  | .move y, h, _ => (only_none y).trans h
  | .record _ _ fs, h, hb => fieldsHygienic_only fs h hb
  | .variant _ _ _ es, h, hb | .list _ es, h, hb | .op _ es, h, hb | .view es, h, hb => allHygienic_only es h hb
  | .field e _, h, hb | .raise e, h, hb | .try e, h, hb | .return e, h, hb | .loop e, h, hb
  | .perform _ e, h, hb => hygienic_only e h hb
  | .index a b, h, hb | .seq a b, h, hb | .while a b, h, hb | .withH _ _ a b, h, hb => by
    at_x h hb; exact ⟨hygienic_only a h.1 hb.1, hygienic_only b h.2 hb.2⟩
  | .closure ps _ _ b, h, hb => by
    at_x h hb
    refine ⟨List.all_eq_true.2 fun p hp => only_own (List.all_eq_true.1 h.1 p hp) ?_, hygienic_only b h.2 hb.2⟩
    rintro rfl; exact hb.1 (List.mem_map_of_mem hp)
  | .call f args _, h, hb => by at_x h hb; exact ⟨hygienic_only f h.1 hb.1, argsHygienic_only args h.2 hb.2⟩
  | .letIn y _ a b, h, hb | .varIn y _ a b, h, hb | .for y _ a b, h, hb | .tryCatch a _ y b _, h, hb => by
    at_x h hb
    exact ⟨⟨only_own h.1.1 hb.1, hygienic_only a h.1.2 hb.2.1⟩, hygienic_only b h.2 hb.2.2⟩
  | .assign ⟨y, path⟩ e, h, hb => by
    at_x h hb
    exact ⟨⟨(only_none y).trans h.1.1, pathHygienic_only path h.1.2 hb.1⟩, hygienic_only e h.2 hb.2⟩
  | .if c _ a b, h, hb => by
    at_x h hb
    exact ⟨⟨hygienic_only c h.1.1 hb.1, hygienic_only a h.1.2 hb.2.1⟩, hygienic_only b h.2 hb.2.2⟩
  | .match e _ arms, h, hb => by at_x h hb; exact ⟨hygienic_only e h.1 hb.1, armsHygienic_only arms h.2 hb.2⟩
  | .form k e, h, _ => only_unused (P := fun z => (Expr.form k e).free z) h
  | .held ns hs b, h, _ => only_unused (P := fun z => (Expr.held ns hs b).free z) h

theorem allHygienic_only : ∀ es : List Expr, allHygienic (blank (ρ.map Prod.fst)) es = true →
    x ∉ allBinds es → allHygienic (only x ρ) es = true
  | [], _, _ => rfl
  | e :: es, h, hb => by at_x h hb; exact ⟨hygienic_only e h.1 hb.1, allHygienic_only es h.2 hb.2⟩

theorem fieldsHygienic_only : ∀ fs : List (Name × Expr), fieldsHygienic (blank (ρ.map Prod.fst)) fs = true →
    x ∉ fieldsBinds fs → fieldsHygienic (only x ρ) fs = true
  | [], _, _ => rfl
  | (_, e) :: fs, h, hb => by at_x h hb; exact ⟨hygienic_only e h.1 hb.1, fieldsHygienic_only fs h.2 hb.2⟩

theorem argsHygienic_only : ∀ args : List Arg, argsHygienic (blank (ρ.map Prod.fst)) args = true →
    x ∉ argsBinds args → argsHygienic (only x ρ) args = true
  | [], _, _ => rfl
  | .value e :: args, h, hb => by at_x h hb; exact ⟨hygienic_only e h.1 hb.1, argsHygienic_only args h.2 hb.2⟩
  | .inout ⟨y, path⟩ :: args, h, hb => by
    at_x h hb
    exact ⟨⟨(only_none y).trans h.1.1, pathHygienic_only path h.1.2 hb.1⟩, argsHygienic_only args h.2 hb.2⟩

theorem pathHygienic_only : ∀ path : List Projection, pathHygienic (blank (ρ.map Prod.fst)) path = true →
    x ∉ pathBinds path → pathHygienic (only x ρ) path = true
  | [], _, _ => rfl
  | .field _ :: path, h, hb => pathHygienic_only path h hb
  | .index i :: path, h, hb => by at_x h hb; exact ⟨hygienic_only i h.1 hb.1, pathHygienic_only path h.2 hb.2⟩

theorem armsHygienic_only : ∀ arms : List Stilt.Arm, armsHygienic (blank (ρ.map Prod.fst)) arms = true →
    x ∉ armsBinds arms → armsHygienic (only x ρ) arms = true
  | [], _, _ => rfl
  | ⟨_, bs, g, b⟩ :: arms, h, hb => by
    at_x h hb
    refine ⟨⟨⟨List.all_eq_true.2 fun y hy => only_own (List.all_eq_true.1 h.1.1.1 y hy) ?_,
      guardHygienic_only g h.1.1.2 hb.2.1⟩, hygienic_only b h.1.2 hb.2.2.1⟩, armsHygienic_only arms h.2 hb.2.2.2⟩
    rintro rfl; exact hb.1 hy

theorem guardHygienic_only : ∀ g : Option Expr, guardHygienic (blank (ρ.map Prod.fst)) g = true →
    x ∉ guardBinds g → guardHygienic (only x ρ) g = true
  | none, _, _ => rfl
  | some g, h, hb => hygienic_only g h hb

end

/-- **Hygiene at one name** (macros.quote-hygiene): `x`, which the template doesn't bind, is free in
the expansion exactly when the template has it as its own, or a fragment that the template uses
does. The template may bind other names of the fragments'. -/
theorem fill_free_at {t : Expr} (ht : hygienic (blank (ρ.map Prod.fst)) t = true) (hb : x ∉ binds t) :
    (fill ρ t).free x = true ↔ Uses ρ (t.free ·) x := by
  have ha := only_alike (x := x) ρ
  rw [fill_same ha, fill_free t (hygienic_only t ht hb)]
  have hn : ρ.lookup x = none ↔ (only x ρ).lookup x = none := by
    have := ha x
    cases h : ρ.lookup x <;> cases h' : (only x ρ).lookup x <;> simp_all
  unfold Uses
  rw [hn]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨z, e, hz, h, he⟩
    have := ha z
    rw [hz] at this
    cases h' : ρ.lookup z with
    | none => rw [h'] at this; cases this
    | some e' => rw [h'] at this; exact ⟨z, e', h', h, (Option.some.inj this).trans he⟩
  · rintro ⟨z, e, hz, h, he⟩
    have := ha z
    rw [hz] at this
    cases h' : (only x ρ).lookup z with
    | none => rw [h'] at this; cases this
    | some e' => rw [h'] at this; exact ⟨z, e', h', h, (Option.some.inj this).symm.trans he⟩

/-- **No hole is left in an expansion**: a name that it uses is the template's and no hole, or a
fragment's, whatever the template binds. -/
theorem fill_holes {t : Expr} (ht : hygienic (blank (ρ.map Prod.fst)) t = true)
    (hx : (fill ρ t).free x = true) :
    (t.free x = true ∧ x ∉ ρ.map Prod.fst) ∨ ∃ p ∈ ρ, p.2.free x = true := by
  by_cases hc : ∃ p ∈ ρ, p.2.free x = true
  · exact .inr hc
  have ha : Alike ρ (blank (ρ.map Prod.fst)) x := by
    intro y
    have hn := none_map (f := fun _ => Expr.unit) y ρ
    rw [← blank_fst] at hn
    cases h : ρ.lookup y with
    | none => rw [h] at hn; cases h' : (blank (ρ.map Prod.fst)).lookup y with
      | none => rfl
      | some e => rw [h'] at hn; cases hn
    | some e =>
      have he : e.free x = false := by
        cases he : e.free x with
        | false => rfl
        | true => exact absurd ⟨_, mem_of_lookup h, he⟩ hc
      rw [h] at hn; cases h' : (blank (ρ.map Prod.fst)).lookup y with
      | none => rw [h'] at hn; cases hn
      | some e' =>
        rw [blank_lookup] at h'
        split at h' <;> cases h'
        simp only [Option.map_some, he]; rfl
  rw [fill_same ha] at hx
  rcases (fill_free t ht).1 hx with ⟨h, hn⟩ | ⟨z, e, hz, _, he⟩
  · refine .inl ⟨h, fun hm => ?_⟩
    rw [blank_lookup, ite_eq_left hm] at hn; cases hn
  · rw [blank_lookup] at hz; split at hz <;> cases hz
    cases he

end Stilt.Staging
