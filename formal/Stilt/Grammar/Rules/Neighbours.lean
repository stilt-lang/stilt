import Stilt.Grammar.Rx

/-!
# Neighbours in the words of a right-hand side

Which symbols a word can have, and which two can stand next to each other in it, are read off the
right-hand side itself: `every` and `beside` go through it once, and `mixes` gives the kinds of
symbols that a word can have together. One that repeats nothing has a list of `words`.
-/

namespace Stilt.Grammar

namespace Rx

variable {T N : Type}

/-- The symbols that end a word. -/
def lasts : Rx T N → List (Sym T N)
  | eps => []
  | sym s => [s]
  | seq a b => lasts b ++ if nullable b then lasts a else []
  | alt a b => lasts a ++ lasts b
  | star a => lasts a

/-- Every symbol of a right-hand side is `q`. -/
def every (q : Sym T N → Bool) : Rx T N → Bool
  | eps => true
  | sym s => q s
  | seq a b | alt a b => every q a && every q b
  | star a => every q a

/-- Every two symbols that can be next to each other are `q`. -/
def beside (q : Sym T N → Sym T N → Bool) : Rx T N → Bool
  | eps | sym _ => true
  | seq a b => beside q a && beside q b && (lasts a).all fun s => (heads b).all (q s)
  | alt a b => beside q a && beside q b
  | star a => beside q a && (lasts a).all fun s => (heads a).all (q s)

theorem mem_lasts {r : Rx T N} {w : List (Sym T N)} (h : Gen r w) :
    ∀ {u : List (Sym T N)} {s : Sym T N}, w = u ++ [s] → s ∈ lasts r := by
  induction h with
  | eps => intro u s h; simp at h
  | sym a => intro u s h; cases u <;> simp_all [lasts]
  | @seq a b u' v' ha hb iha ihb =>
    intro u s h
    simp only [lasts, List.mem_append]
    rcases List.eq_nil_or_concat v' with rfl | ⟨v, t, rfl⟩
    · rw [nullable_iff.2 hb]
      exact .inr (iha (by simpa using h))
    · refine .inl (ihb (u := v) ?_)
      rw [List.concat_eq_append, ← List.append_assoc] at h
      simp [(List.append_inj' h rfl).2]
  | left _ ih => exact fun h => List.mem_append_left _ (ih h)
  | right _ ih => exact fun h => List.mem_append_right _ (ih h)
  | none => intro u s h; simp at h
  | @more a u' v' _ _ iha ihv =>
    intro u s h
    rcases List.eq_nil_or_concat v' with rfl | ⟨v, t, rfl⟩
    · exact iha (by simpa using h)
    · refine ihv (u := v) ?_
      rw [List.concat_eq_append, ← List.append_assoc] at h
      simp [(List.append_inj' h rfl).2]

theorem every_spec {q : Sym T N → Bool} {r : Rx T N} {w : List (Sym T N)} (h : Gen r w) :
    every q r → ∀ s ∈ w, q s := by
  induction h with
  | eps | none => simp
  | sym a => simp [every]
  | seq _ _ iha ihb =>
    intro h s hs
    simp only [every, Bool.and_eq_true] at h
    exact (List.mem_append.1 hs).elim (iha h.1 s) (ihb h.2 s)
  | left _ ih => exact fun h => ih (by simp_all [every])
  | right _ ih => exact fun h => ih (by simp_all [every])
  | more _ _ iha ihv => exact fun h s hs => (List.mem_append.1 hs).elim (iha h s) (ihv h s)

/-- Two symbols next to each other in two words are so in one of them, or are its end and the start
of the other. -/
theorem split_pair {u v x y : List (Sym T N)} {s t : Sym T N} (h : u ++ v = x ++ s :: t :: y) :
    (∃ y', u = x ++ s :: t :: y') ∨ (u = x ++ [s] ∧ v = t :: y) ∨ ∃ x', v = x' ++ s :: t :: y := by
  rcases List.append_eq_append_iff.1 h with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
  · exact .inr (.inr ⟨z, hz'⟩)
  · match z with
    | [] => exact .inr (.inr ⟨[], by simpa using hz'.symm⟩)
    | [a] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hz'
      exact .inr (.inl ⟨by rw [hz, hz'.1], hz'.2.symm⟩)
    | a :: b :: z =>
      simp only [List.cons_append, List.cons.injEq] at hz'
      exact .inl ⟨z, by rw [hz, hz'.1, hz'.2.1]⟩

theorem beside_spec {q : Sym T N → Sym T N → Bool} {r : Rx T N} {w : List (Sym T N)}
    (h : Gen r w) : beside q r → ∀ x s t y, w = x ++ s :: t :: y → q s t := by
  induction h with
  | eps | none => intro _ x s t y h; simp at h
  | sym a =>
    intro _ x s t y h
    have := congrArg List.length h
    simp only [List.length_cons, List.length_nil, List.length_append] at this
    omega
  | @seq a b u v ha hb iha ihb =>
    intro h x s t y hw
    simp only [beside, Bool.and_eq_true] at h
    rcases split_pair hw with ⟨y', h'⟩ | ⟨h₁, h₂⟩ | ⟨x', h'⟩
    · exact iha h.1.1 _ _ _ _ h'
    · exact List.all_eq_true.1 (List.all_eq_true.1 h.2 s (mem_lasts ha h₁)) t (mem_heads (h₂ ▸ hb))
    · exact ihb h.1.2 _ _ _ _ h'
  | left _ ih => exact fun h => ih (by simp_all [beside])
  | right _ ih => exact fun h => ih (by simp_all [beside])
  | @more a u v ha hv iha ihv =>
    intro h x s t y hw
    have h' := h
    simp only [beside, Bool.and_eq_true] at h
    rcases split_pair hw with ⟨y', e⟩ | ⟨h₁, h₂⟩ | ⟨x', e⟩
    · exact iha h.1 _ _ _ _ e
    · exact List.all_eq_true.1 (List.all_eq_true.1 h.2 s (mem_lasts ha h₁)) t
        (show t ∈ heads (star a) from mem_heads (h₂ ▸ hv))
    · exact ihv h' _ _ _ _ e

/-! ## The kinds of symbols that a word has -/

/-- What two parts of a word have, together. -/
def both (a b : List Bool) : List Bool := a.zipWith (· || ·) b

theorem both_comm (a b : List Bool) : both a b = both b a :=
  List.zipWith_comm_of_comm Bool.or_comm

theorem both_assoc (a b c : List Bool) : both (both a b) c = both a (both b c) := by
  induction a generalizing b c with
  | nil => simp [both]
  | cons x a ih =>
    cases b with
    | nil => simp [both]
    | cons y b =>
      cases c with
      | nil => simp [both]
      | cons z c =>
        have := ih b c
        simp only [both] at this
        simp [both, this, Bool.or_assoc]

theorem both_self (a : List Bool) : both a a = a := by
  induction a with
  | nil => rfl
  | cons x a _ => simp [both]

/-- What some of the words `l` have together, or none of them. -/
def unions (zero : List Bool) : List (List Bool) → List (List Bool)
  | [] => [zero]
  | a :: l => let us := unions zero l; (us ++ us.map (both a)).eraseDups

theorem unions_zero (zero : List Bool) (l : List (List Bool)) : zero ∈ unions zero l := by
  induction l with
  | nil => simp [unions]
  | cons a l ih => simp [unions, List.mem_eraseDups, ih]

theorem unions_both {zero a b : List Bool} {l : List (List Bool)} (ha : a ∈ l) :
    b ∈ unions zero l → both a b ∈ unions zero l := by
  induction l generalizing b with
  | nil => cases ha
  | cons c l ih =>
    simp only [unions, List.mem_eraseDups, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 ha with rfl | ha
    · rintro (h | ⟨z, h, rfl⟩)
      · exact .inr ⟨b, h, rfl⟩
      · exact .inr ⟨z, h, by rw [← both_assoc, both_self]⟩
    · rintro (h | ⟨z, h, rfl⟩)
      · exact .inl (ih ha h)
      · exact .inr ⟨_, ih ha h, by rw [← both_assoc, both_comm c a, both_assoc]⟩

/-- The kinds of symbols, one for each of `ps`, that a word can have together. -/
def mixes (ps : List (Sym T N → Bool)) : Rx T N → List (List Bool)
  | eps => [ps.map fun _ => false]
  | sym s => [ps.map (· s)]
  | seq a b => let bs := mixes ps b; ((mixes ps a).flatMap fun x => bs.map (both x)).eraseDups
  | alt a b => (mixes ps a ++ mixes ps b).eraseDups
  | star a => unions (ps.map fun _ => false) (mixes ps a)

theorem both_map (ps : List (Sym T N → Bool)) (u v : List (Sym T N)) :
    both (ps.map u.any) (ps.map v.any) = ps.map (u ++ v).any := by
  induction ps with
  | nil => rfl
  | cons p ps _ => simp [both]

theorem mixes_spec {ps : List (Sym T N → Bool)} {r : Rx T N} {w : List (Sym T N)} (h : Gen r w) :
    ps.map w.any ∈ mixes ps r := by
  have none_ : ps.map (([] : List (Sym T N)).any) = ps.map fun _ => false := by simp
  induction h with
  | eps => simp [mixes]
  | sym s => simp [mixes]
  | seq _ _ iha ihb =>
    simp only [mixes, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
    exact ⟨_, iha, _, ihb, both_map ps _ _⟩
  | left _ ih => simp only [mixes, List.mem_eraseDups, List.mem_append]; exact .inl ih
  | right _ ih => simp only [mixes, List.mem_eraseDups, List.mem_append]; exact .inr ih
  | none => rw [none_]; exact unions_zero _ _
  | more _ _ iha ihv => rw [← both_map]; exact unions_both iha ihv

/-! ## The words of a right-hand side that repeats nothing -/

/-- All its words, or `none` when it has a repetition. -/
def words : Rx T N → Option (List (List (Sym T N)))
  | eps => some [[]]
  | sym s => some [[s]]
  | seq a b => do
    let us ← words a
    let vs ← words b
    pure (us.flatMap fun u => vs.map (u ++ ·))
  | alt a b => do
    let us ← words a
    let vs ← words b
    pure (us ++ vs)
  | star _ => none

theorem words_spec {r : Rx T N} {w : List (Sym T N)} (h : Gen r w) :
    ∀ {l : List (List (Sym T N))}, words r = some l → w ∈ l := by
  induction h with
  | eps => simp [words]
  | sym s => simp [words]
  | seq _ _ iha ihb =>
    intro l hl
    simp only [words, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨us, hu, vs, hv, rfl⟩ := hl
    exact List.mem_flatMap.2 ⟨_, iha hu, List.mem_map.2 ⟨_, ihb hv, rfl⟩⟩
  | left _ ih =>
    intro l hl
    simp only [words, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨us, hu, vs, _, rfl⟩ := hl
    exact List.mem_append_left _ (ih hu)
  | right _ ih =>
    intro l hl
    simp only [words, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨us, _, vs, hv, rfl⟩ := hl
    exact List.mem_append_right _ (ih hv)
  | none => intro l hl; simp [words] at hl
  | more _ _ _ _ => intro l hl; simp [words] at hl

end Rx

end Stilt.Grammar
