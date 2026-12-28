import Stilt.Generics
import Stilt.Staging.Fill

/-!
# An expansion is hygienic

`fill_free`: a variable is free in an expansion exactly when the template uses it as its own, or
when a fragment that the template uses does (macros.hygiene, macros.quote-hygiene), over every
form of the calculus that binds a name. `own_mark` gives the premise: a name that the expansion
`k` marks is in no code that the user wrote, and `mark_inj` keeps two expansions apart.
-/

namespace Stilt.Staging

variable {ρ : Fragments} {x : Name}

/-- `x` is one of the names that `P` gives and no hole, or is used by the fragment of a hole that
`P` gives. -/
def Uses (ρ : Fragments) (P : Name → Bool) (x : Name) : Prop :=
  (P x = true ∧ ρ.lookup x = none) ∨ ∃ z e, ρ.lookup z = some e ∧ P z = true ∧ e.free x = true

theorem uses_none : false = true ↔ Uses ρ (fun _ => false) x :=
  ⟨fun h => Bool.noConfusion h, fun h => by rcases h with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h⟩

theorem uses_or {P Q : Name → Bool} {a b : Bool} (ha : a = true ↔ Uses ρ P x)
    (hb : b = true ↔ Uses ρ Q x) : (a || b) = true ↔ Uses ρ (fun z => P z || Q z) x := by
  rw [Bool.or_eq_true, ha, hb]
  simp only [Uses, Bool.or_eq_true]
  constructor
  · rintro ((⟨h, h'⟩ | ⟨z, e, h, h', h''⟩) | (⟨h, h'⟩ | ⟨z, e, h, h', h''⟩))
    · exact .inl ⟨.inl h, h'⟩
    · exact .inr ⟨z, e, h, .inl h', h''⟩
    · exact .inl ⟨.inr h, h'⟩
    · exact .inr ⟨z, e, h, .inr h', h''⟩
  · rintro (⟨h | h, h'⟩ | ⟨z, e, h, h' | h', h''⟩)
    · exact .inl (.inl ⟨h, h'⟩)
    · exact .inr (.inl ⟨h, h'⟩)
    · exact .inl (.inr ⟨z, e, h, h', h''⟩)
    · exact .inr (.inr ⟨z, e, h, h', h''⟩)

theorem own_spec {y : Name} (h : own ρ y = true) {z : Name} {e : Expr} (hz : ρ.lookup z = some e) :
    z ≠ y ∧ e.free y = false := by
  have := List.all_eq_true.1 h (z, e) (mem_of_lookup hz)
  simpa using this

/-- Binders of the template hide none of a fragment's names. `hid z` says that the binders bind
`z`, and each name that they bind is the template's own. -/
theorem uses_bind {hid P : Name → Bool} {b : Bool} (h : ∀ y, hid y = true → own ρ y = true)
    (hb : b = true ↔ Uses ρ P x) : (!hid x && b) = true ↔ Uses ρ (fun z => !hid z && P z) x := by
  rw [Bool.and_eq_true, hb]
  simp only [Uses, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hx, ⟨h₁, h₂⟩ | ⟨z, e, hz, h₁, h₂⟩⟩
    · exact .inl ⟨⟨hx, h₁⟩, h₂⟩
    · refine .inr ⟨z, e, hz, ⟨?_, h₁⟩, h₂⟩
      cases hh : hid z with
      | false => rfl
      | true => exact absurd rfl (own_spec (h z hh) hz).1
  · rintro (⟨⟨hx, h₁⟩, h₂⟩ | ⟨z, e, hz, ⟨_, h₁⟩, h₂⟩)
    · exact ⟨hx, .inl ⟨h₁, h₂⟩⟩
    · refine ⟨?_, .inr ⟨z, e, hz, h₁, h₂⟩⟩
      cases hh : hid x with
      | false => rfl
      | true => rw [(own_spec (h x hh) hz).2] at h₂; cases h₂

theorem uses_let {y : Name} {P : Name → Bool} {b : Bool} (h : own ρ y = true)
    (hb : b = true ↔ Uses ρ P x) : (y != x && b) = true ↔ Uses ρ (fun z => y != z && P z) x :=
  uses_bind (hid := (y == ·)) (fun z hz => by rwa [← beq_iff_eq.1 hz]) hb

theorem uses_root {y : Name} (h : ρ.lookup y = none) :
    (y == x) = true ↔ Uses ρ (fun z => y == z) x := by
  simp only [Uses, beq_iff_eq]
  constructor
  · rintro rfl; exact .inl ⟨rfl, h⟩
  · rintro (⟨h, _⟩ | ⟨z, e, hz, rfl, _⟩)
    · exact h
    · rw [h] at hz; cases hz

/-- Code without a hole is left as it is. -/
theorem uses_whole {P : Name → Bool} (h : (ρ.all fun p => !P p.1) = true) :
    P x = true ↔ Uses ρ P x := by
  have hn : ∀ z e, ρ.lookup z = some e → P z = false := fun z e hz => by
    simpa using List.all_eq_true.1 h (z, e) (mem_of_lookup hz)
  constructor
  · intro hx
    refine .inl ⟨hx, ?_⟩
    cases hl : ρ.lookup x with
    | none => rfl
    | some e => rw [hn x e hl] at hx; cases hx
  · rintro (⟨h, _⟩ | ⟨z, e, hz, h, _⟩)
    · exact h
    · rw [hn z e hz] at h; cases h

local macro "hy" h:ident : tactic =>
  `(tactic| simp only [hygienic, allHygienic, fieldsHygienic, argsHygienic, pathHygienic,
    armsHygienic, guardHygienic, Bool.and_eq_true, Option.isNone_iff_eq_none] at $h:ident)

mutual

/-- **Hygiene** (macros.hygiene, macros.quote-hygiene): a variable is free in the expansion exactly
when the template uses it as its own name, or a fragment that the template uses does. -/
theorem fill_free : ∀ (t : Expr), hygienic ρ t = true →
    ((fill ρ t).free x = true ↔ Uses ρ (fun z => t.free z) x)
  | .var y, _ => by
    simp only [fill]
    cases hy : ρ.lookup y with
    | none => exact uses_root hy
    | some e =>
      simp only [Option.getD_some, Uses, Expr.free, beq_iff_eq]
      constructor
      · intro h; exact .inr ⟨y, e, hy, rfl, h⟩
      · rintro (⟨rfl, h⟩ | ⟨z, e', hz, rfl, h⟩)
        · rw [h] at hy; cases hy
        · rw [hy] at hz; cases hz; exact h
  | .move y, h => by hy h; exact uses_root h
  | .int _, _ | .bool _, _ | .unit, _ | .break, _ | .continue, _ | .fnRef .., _ | .method .., _ => uses_none
  | .record _ _ fs, h => fieldsFill_free fs h
  | .variant _ _ _ es, h | .list _ es, h | .op _ es, h | .view es, h => allFill_free es h
  | .field e _, h | .raise e, h | .try e, h | .return e, h | .loop e, h | .perform _ e, h => fill_free e h
  | .index a b, h | .seq a b, h | .while a b, h | .withH _ _ a b, h => by
    hy h; exact uses_or (fill_free a h.1) (fill_free b h.2)
  | .closure ps _ _ body, h => by
    hy h
    refine uses_bind (hid := fun z => ps.any (·.name == z)) (fun z hz => ?_) (fill_free body h.2)
    obtain ⟨p, hp, hz⟩ := List.any_eq_true.1 hz
    rw [← beq_iff_eq.1 hz]
    exact List.all_eq_true.1 h.1 p hp
  | .call f args _, h => by hy h; exact uses_or (fill_free f h.1) (argsFill_free args h.2)
  | .letIn y _ a b, h | .varIn y _ a b, h | .for y _ a b, h | .tryCatch a _ y b _, h => by
    hy h; exact uses_or (fill_free a h.1.2) (uses_let h.1.1 (fill_free b h.2))
  | .assign ⟨y, path⟩ e, h => by
    hy h; exact uses_or (uses_or (uses_root h.1.1) (pathFill_free path h.1.2)) (fill_free e h.2)
  | .if c _ a b, h => by
    hy h; exact uses_or (uses_or (fill_free c h.1.1) (fill_free a h.1.2)) (fill_free b h.2)
  | .match e _ arms, h => by hy h; exact uses_or (fill_free e h.1) (armsFill_free arms h.2)
  | .form k e, h => uses_whole (P := fun z => (Expr.form k e).free z) h
  | .held ns hs b, h => uses_whole (P := fun z => (Expr.held ns hs b).free z) h

theorem allFill_free : ∀ (es : List Expr), allHygienic ρ es = true →
    (exprsFree x (fillAll ρ es) = true ↔ Uses ρ (fun z => exprsFree z es) x)
  | [], _ => uses_none
  | e :: es, h => by hy h; exact uses_or (fill_free e h.1) (allFill_free es h.2)

theorem fieldsFill_free : ∀ (fs : List (Name × Expr)), fieldsHygienic ρ fs = true →
    (fieldsFree x (fillFields ρ fs) = true ↔ Uses ρ (fun z => fieldsFree z fs) x)
  | [], _ => uses_none
  | (_, e) :: fs, h => by hy h; exact uses_or (fill_free e h.1) (fieldsFill_free fs h.2)

theorem argsFill_free : ∀ (args : List Arg), argsHygienic ρ args = true →
    (argsFree x (fillArgs ρ args) = true ↔ Uses ρ (fun z => argsFree z args) x)
  | [], _ => uses_none
  | .value e :: args, h => by hy h; exact uses_or (fill_free e h.1) (argsFill_free args h.2)
  | .inout ⟨_, path⟩ :: args, h => by
    hy h; exact uses_or (uses_or (uses_root h.1.1) (pathFill_free path h.1.2)) (argsFill_free args h.2)

theorem pathFill_free : ∀ (path : List Projection), pathHygienic ρ path = true →
    (pathFree x (fillPath ρ path) = true ↔ Uses ρ (fun z => pathFree z path) x)
  | [], _ => uses_none
  | .field _ :: path, h => pathFill_free path h
  | .index i :: path, h => by hy h; exact uses_or (fill_free i h.1) (pathFill_free path h.2)

theorem armsFill_free : ∀ (arms : List Stilt.Arm), armsHygienic ρ arms = true →
    (armsFree x (fillArms ρ arms) = true ↔ Uses ρ (fun z => armsFree z arms) x)
  | [], _ => uses_none
  | ⟨_, bs, g, b⟩ :: arms, h => by
    hy h
    refine uses_or (uses_bind (hid := bs.contains) (fun z hz => ?_)
      (uses_or (guardFill_free g h.1.1.2) (fill_free b h.1.2))) (armsFill_free arms h.2)
    exact List.all_eq_true.1 h.1.1.1 z (by simpa using hz)

theorem guardFill_free : ∀ (g : Option Expr), guardHygienic ρ g = true →
    (guardFree x (fillGuard ρ g) = true ↔ Uses ρ (fun z => guardFree z g) x)
  | none, _ => uses_none
  | some g, h => fill_free g h

end

/-! ## Fresh names -/

/-- A name that a program can write. -/
def Unmarked (x : Name) : Prop := '#' ∉ x.toList

/-- **A marked name is the template's own** (macros.hygiene): no fragment uses it, and no hole has
it. -/
theorem own_mark (k : Nat) (y : Name) (h : ∀ p ∈ ρ, Unmarked p.1 ∧ ∀ z, p.2.free z = true → Unmarked z) :
    own ρ (mark k y) = true := by
  have hm : '#' ∈ (mark k y).toList := by simp [mark]
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨h₁, h₂⟩ := h p hp
  rw [Bool.and_eq_true]
  refine ⟨bne_iff_ne.2 fun he => h₁ (he ▸ hm), ?_⟩
  cases hf : p.2.free (mark k y) with
  | false => rfl
  | true => exact absurd hm (h₂ _ hf)

theorem cut_mark (n : Nat) : ∀ {l : List Char}, '#' ∉ l →
    (l ++ List.replicate (n + 1) '#').takeWhile (· != '#') = l
  | [], _ => by simp [List.replicate_succ]
  | c :: l, h => by
    rw [List.mem_cons, not_or] at h
    have hc : (c != '#') = true := bne_iff_ne.2 (Ne.symm h.1)
    simp only [List.cons_append, List.takeWhile_cons, hc, ite_true, cut_mark n h.2]

/-- **A name is fresh in each expansion**: two expansions, or two names of one, never have the
same marked name. -/
theorem mark_inj {k k' : Nat} {y z : Name} (hy : Unmarked y) (hz : Unmarked z)
    (h : mark k y = mark k' z) : k = k' ∧ y = z := by
  have h' : y.toList ++ List.replicate (k + 1) '#' = z.toList ++ List.replicate (k' + 1) '#' := by
    have := congrArg String.toList h
    simpa [mark] using this
  have hl : y.toList = z.toList := by rw [← cut_mark k hy, ← cut_mark k' hz, h']
  refine ⟨?_, String.ext hl⟩
  have := congrArg List.length h'
  simp [hl] at this
  exact this

end Stilt.Staging
