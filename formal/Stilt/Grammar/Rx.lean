/-!
# Right-hand sides

A production's right-hand side, in the notation of the Reference's syntax chapter, is
a regular expression over symbols: classes of tokens and names of productions. This
module gives the words that one generates, and reads them one symbol at a time.
-/

namespace Stilt.Grammar

/-- What a right-hand side is made of: a class of tokens, or the name of a production. -/
inductive Sym (T N : Type) where
  | term (t : T)
  | node (n : N)
  deriving DecidableEq, Repr

/-- A right-hand side: nothing, a symbol, `a b`, `a | b` or `{ a }`. -/
inductive Rx (T N : Type) where
  | eps
  | sym (s : Sym T N)
  | seq (a b : Rx T N)
  | alt (a b : Rx T N)
  | star (a : Rx T N)
  deriving DecidableEq, Repr

namespace Rx

variable {T N : Type}

/-- `[ a ]`. -/
def opt (a : Rx T N) : Rx T N := alt a eps

/-- The words of symbols that a right-hand side generates (syntax.notation). -/
inductive Gen : Rx T N → List (Sym T N) → Prop where
  | eps : Gen eps []
  | sym (s : Sym T N) : Gen (sym s) [s]
  | seq {a b : Rx T N} {u v : List (Sym T N)} : Gen a u → Gen b v → Gen (seq a b) (u ++ v)
  | left {a b : Rx T N} {u : List (Sym T N)} : Gen a u → Gen (alt a b) u
  | right {a b : Rx T N} {u : List (Sym T N)} : Gen b u → Gen (alt a b) u
  | none {a : Rx T N} : Gen (star a) []
  | more {a : Rx T N} {u v : List (Sym T N)} : Gen a u → Gen (star a) v → Gen (star a) (u ++ v)

/-- Whether a right-hand side generates the empty word. -/
def nullable : Rx T N → Bool
  | eps | star _ => true
  | sym _ => false
  | seq a b => nullable a && nullable b
  | alt a b => nullable a || nullable b

theorem nullable_iff {r : Rx T N} : r.nullable ↔ Gen r [] := by
  induction r with
  | eps => simp [nullable, Gen.eps]
  | sym s => simp only [nullable, Bool.false_eq_true, false_iff]; intro h; cases h
  | star a _ => simp [nullable, Gen.none]
  | seq a b iha ihb =>
    simp only [nullable, Bool.and_eq_true, iha, ihb]
    constructor
    · rintro ⟨ha, hb⟩
      exact .seq ha hb
    · intro h
      generalize hw : ([] : List (Sym T N)) = w at h
      cases h with
      | seq ha hb =>
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hw.symm
        exact ⟨ha, hb⟩
  | alt a b iha ihb =>
    simp only [nullable, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro (h | h)
      · exact .left h
      · exact .right h
    · intro h
      cases h with
      | left h => exact .inl h
      | right h => exact .inr h

/-- The symbols that begin a word. -/
def heads : Rx T N → List (Sym T N)
  | eps => []
  | sym s => [s]
  | seq a b => heads a ++ if nullable a then heads b else []
  | alt a b => heads a ++ heads b
  | star a => heads a

/-- `a b`, where an empty `a` is left out. -/
def join (a b : Rx T N) : Rx T N :=
  match a with
  | eps => b
  | a => seq a b

theorem gen_join {a b : Rx T N} {w : List (Sym T N)} :
    Gen (join a b) w ↔ ∃ u v, w = u ++ v ∧ Gen a u ∧ Gen b v := by
  have hseq : ∀ {a b : Rx T N}, Gen (seq a b) w ↔ ∃ u v, w = u ++ v ∧ Gen a u ∧ Gen b v := by
    intro a b
    constructor
    · intro h
      cases h with
      | seq ha hb => exact ⟨_, _, rfl, ha, hb⟩
    · rintro ⟨u, v, rfl, ha, hb⟩
      exact .seq ha hb
  cases a with
  | eps =>
    constructor
    · exact fun h => ⟨[], w, rfl, .eps, h⟩
    · rintro ⟨u, v, rfl, ha, hb⟩
      cases ha
      exact hb
  | _ => exact hseq

variable [DecidableEq T] [DecidableEq N]

/-- What can follow a first symbol `s`: the word goes on with a word of one of these. -/
def after (s : Sym T N) : Rx T N → List (Rx T N)
  | eps => []
  | sym s' => if s = s' then [eps] else []
  | seq a b => (after s a).map (join · b) ++ if nullable a then after s b else []
  | alt a b => after s a ++ after s b
  | star a => (after s a).map (join · (star a))

theorem gen_cons {s : Sym T N} {w : List (Sym T N)} {r : Rx T N} :
    Gen r (s :: w) ↔ ∃ r' ∈ after s r, Gen r' w := by
  induction r generalizing w with
  | eps => simp only [after, List.not_mem_nil, false_and, exists_false, iff_false]; intro h; cases h
  | sym s' =>
    simp only [after]
    constructor
    · intro h
      cases h
      simp [Gen.eps]
    · rintro ⟨r', hr, h⟩
      split at hr
      · rename_i hs
        simp only [List.mem_singleton] at hr
        subst hr
        cases h
        rw [hs]
        exact .sym s'
      · cases hr
  | alt a b iha ihb =>
    simp only [after, List.mem_append]
    constructor
    · intro h
      cases h with
      | left h => obtain ⟨r, hr, h⟩ := iha.1 h; exact ⟨r, .inl hr, h⟩
      | right h => obtain ⟨r, hr, h⟩ := ihb.1 h; exact ⟨r, .inr hr, h⟩
    · rintro ⟨r, hr | hr, h⟩
      · exact .left (iha.2 ⟨r, hr, h⟩)
      · exact .right (ihb.2 ⟨r, hr, h⟩)
  | seq a b iha ihb =>
    simp only [after, List.mem_append, List.mem_map]
    constructor
    · intro h
      generalize hx : s :: w = x at h
      cases h with
      | @seq _ _ u v ha hb =>
        cases u with
        | nil =>
          simp only [List.nil_append] at hx
          subst hx
          obtain ⟨r, hr, h⟩ := ihb.1 hb
          exact ⟨r, .inr (by simp [nullable_iff.2 ha, hr]), h⟩
        | cons s' u =>
          cases hx
          obtain ⟨r, hr, h⟩ := iha.1 ha
          exact ⟨_, .inl ⟨r, hr, rfl⟩, gen_join.2 ⟨u, v, rfl, h, hb⟩⟩
    · rintro ⟨r, ⟨r', hr, rfl⟩ | hr, h⟩
      · obtain ⟨u, v, rfl, hu, hv⟩ := gen_join.1 h
        exact .seq (iha.2 ⟨r', hr, hu⟩) hv
      · split at hr
        · rename_i hn
          exact .seq (nullable_iff.1 hn) (ihb.2 ⟨r, hr, h⟩)
        · cases hr
  | star a iha =>
    simp only [after, List.mem_map]
    constructor
    · intro h
      generalize hx : s :: w = x at h
      generalize hy : star a = y at h
      induction h with
      | none => cases hx
      | @more a' u v ha hs _ ihv =>
        cases hy
        cases u with
        | nil => exact ihv hx rfl
        | cons s' u =>
          cases hx
          obtain ⟨r, hr, h⟩ := iha.1 ha
          exact ⟨_, ⟨r, hr, rfl⟩, gen_join.2 ⟨u, v, rfl, h, hs⟩⟩
      | _ => cases hy
    · rintro ⟨r, ⟨r', hr, rfl⟩, h⟩
      obtain ⟨u, v, rfl, hu, hv⟩ := gen_join.1 h
      exact .more (iha.2 ⟨r', hr, hu⟩) hv

omit [DecidableEq T] [DecidableEq N] in
theorem mem_heads {s : Sym T N} {w : List (Sym T N)} {r : Rx T N} (h : Gen r (s :: w)) :
    s ∈ heads r := by
  induction r generalizing w with
  | eps => cases h
  | sym s' => cases h; simp [heads]
  | alt a b iha ihb =>
    simp only [heads, List.mem_append]
    cases h with
    | left h => exact .inl (iha h)
    | right h => exact .inr (ihb h)
  | seq a b iha ihb =>
    simp only [heads, List.mem_append]
    generalize hx : s :: w = x at h
    cases h with
    | @seq _ _ u v ha hb =>
      cases u with
      | nil =>
        simp only [List.nil_append] at hx
        subst hx
        exact .inr (by simp [nullable_iff.2 ha, ihb hb])
      | cons s' u => cases hx; exact .inl (iha ha)
  | star a iha =>
    simp only [heads]
    generalize hx : s :: w = x at h
    generalize hy : star a = y at h
    induction h with
    | none => cases hx
    | @more a' u v ha hs _ ihv =>
      cases hy
      cases u with
      | nil => exact ihv hx rfl
      | cons s' u => cases hx; exact iha ha
    | _ => cases hy

end Rx

/-! ## Points of a production

The point that a word of symbols leads to is the list of the right-hand sides that can
finish it. -/

/-- A point inside a production. -/
abbrev Point (T N : Type) := List (Rx T N)

namespace Point

variable {T N : Type} [DecidableEq T] [DecidableEq N]

/-- The words that finish a production from a point. -/
def Gen (p : Point T N) (w : List (Sym T N)) : Prop := ∃ r ∈ p, r.Gen w

/-- Whether the production can end at a point. -/
def nullable (p : Point T N) : Bool := p.any (·.nullable)

/-- The symbols that can come next at a point, each once. -/
def heads (p : Point T N) : List (Sym T N) := (p.flatMap (·.heads)).eraseDups

/-- The point after a symbol. -/
def next (p : Point T N) (s : Sym T N) : Point T N := (p.flatMap (·.after s)).eraseDups

omit [DecidableEq T] [DecidableEq N] in
theorem nullable_iff {p : Point T N} : p.nullable ↔ p.Gen [] := by
  simp [nullable, Gen, Rx.nullable_iff]

theorem gen_cons {p : Point T N} {s : Sym T N} {w : List (Sym T N)} :
    p.Gen (s :: w) ↔ (p.next s).Gen w := by
  simp only [Gen, next, List.mem_eraseDups, List.mem_flatMap, Rx.gen_cons]
  constructor
  · rintro ⟨r, hr, r', hr', h⟩
    exact ⟨r', ⟨r, hr, hr'⟩, h⟩
  · rintro ⟨r', ⟨r, hr, hr'⟩, h⟩
    exact ⟨r, hr, r', hr', h⟩

theorem mem_heads {p : Point T N} {s : Sym T N} {w : List (Sym T N)} (h : p.Gen (s :: w)) :
    s ∈ p.heads := by
  obtain ⟨r, hr, h⟩ := h
  simp only [heads, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨r, hr, Rx.mem_heads h⟩

end Point

end Stilt.Grammar
