import Stilt.Grammar.Conflicts

/-!
# Checking a grammar

A grammar has finitely many points, so what the parser needs of it, and which choices
it leaves, are decided by going through them. `Tables` holds the sets that the check
compares: `Tables.sound` and `Tables.listed` turn a check that passes into the
hypotheses of the parser's theorems.
-/

namespace Stilt.Grammar

variable {T N : Type} [DecidableEq T] [DecidableEq N]

namespace Grammar

/-- Everything that `next` leads to from `todo`, with `seen`, or `none` if there are more than `fuel`
steps to it. -/
def collect {α : Type} [DecidableEq α] (next : α → List α) :
    (fuel : Nat) → (todo seen : List α) → Option (List α)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, p :: todo, seen =>
    if seen.contains p then collect next fuel todo seen
    else collect next fuel (next p ++ todo) (p :: seen)

theorem collect_spec {α : Type} [DecidableEq α] {next : α → List α} {fuel : Nat}
    {todo seen ps : List α} (h : collect next fuel todo seen = some ps)
    (hs : ∀ p ∈ seen, ∀ q ∈ next p, q ∈ seen ∨ q ∈ todo) :
    (∀ p ∈ todo, p ∈ ps) ∧ (∀ p ∈ seen, p ∈ ps) ∧ ∀ p ∈ ps, ∀ q ∈ next p, q ∈ ps := by
  induction fuel generalizing todo seen with
  | zero =>
    cases todo with
    | nil =>
      cases h
      exact ⟨by simp, fun p hp => hp, fun p hp q hq => by simpa using hs p hp q hq⟩
    | cons p todo => cases h
  | succ fuel ih =>
    cases todo with
    | nil =>
      cases h
      exact ⟨by simp, fun p hp => hp, fun p hp q hq => by simpa using hs p hp q hq⟩
    | cons p todo =>
      simp only [collect] at h
      split at h
      · rename_i hc
        have hm : p ∈ seen := by simpa using hc
        obtain ⟨h₁, h₂, h₃⟩ := ih h fun r hr q hq => by
          rcases hs r hr q hq with h | h
          · exact .inl h
          · rcases List.mem_cons.1 h with h | h
            · exact .inl (h ▸ hm)
            · exact .inr h
        refine ⟨fun q hq => ?_, h₂, h₃⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h₂ _ hm
        · exact h₁ q hq
      · obtain ⟨h₁, h₂, h₃⟩ := ih h fun r hr q hq => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact .inr (List.mem_append_left _ hq)
          · rcases hs r hr q hq with h | h
            · exact .inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.1 h with h | h
              · exact .inl (h ▸ List.mem_cons_self)
              · exact .inr (List.mem_append_right _ h)
        refine ⟨fun q hq => ?_, fun q hq => h₂ q (List.mem_cons_of_mem _ hq), h₃⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h₂ _ List.mem_cons_self
        · exact h₁ q (List.mem_append_right _ hq)

/-- The points inside the production of a name. -/
def points (g : Grammar T N) (fuel : Nat) (n : N) : Option (List (Point T N)) :=
  collect (fun p => p.heads.map p.next) fuel [[g.rhs n]] []

theorem mem_points {g : Grammar T N} {fuel : Nat} {n : N} {ps : List (Point T N)}
    (h : g.points fuel n = some ps) {p : Point T N} (hp : g.Reach n p) : p ∈ ps := by
  obtain ⟨h₁, _, h₃⟩ := collect_spec h (by simp)
  induction hp with
  | start => exact h₁ _ (by simp)
  | step _ hs ih => exact h₃ _ ih _ (List.mem_map_of_mem hs)

/-! ## Sets of classes -/

/-- Whether one set holds another. -/
def subset (a b : Nat) : Bool := a &&& b == a

theorem subset_iff {a b : Nat} : subset a b ↔ ∀ x, a.testBit x → b.testBit x := by
  simp only [subset, beq_iff_eq]
  constructor
  · intro h x hx
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hx
    exact hx.2
  · intro h
    refine Nat.eq_of_testBit_eq fun x => ?_
    rw [Nat.testBit_and]
    cases ha : a.testBit x with
    | false => rfl
    | true => simp [h x ha]

/-- What a list of symbols begins with. -/
def union (g : Grammar T N) : List (Sym T N) → Nat
  | [] => 0
  | s :: ss => g.begins s ||| union g ss

omit [DecidableEq T] [DecidableEq N] in
theorem testBit_union {g : Grammar T N} {ss : List (Sym T N)} {x : Nat} :
    (g.union ss).testBit x ↔ ∃ s ∈ ss, (g.begins s).testBit x := by
  induction ss with
  | nil => simp [union]
  | cons s ss ih => simp [union, Nat.testBit_or, ih]

/-- Whether symbols begin with classes that are apart. -/
def disjoint (g : Grammar T N) : List (Sym T N) → Bool
  | [] => true
  | s :: ss => g.begins s &&& g.union ss == 0 && disjoint g ss

omit [DecidableEq T] [DecidableEq N] in
theorem disjoint_spec {g : Grammar T N} {ss : List (Sym T N)} (h : g.disjoint ss) :
    ∀ s ∈ ss, ∀ s' ∈ ss, s ≠ s' → ∀ c, (g.begins s).testBit c → (g.begins s').testBit c = false := by
  induction ss with
  | nil => simp
  | cons t ss ih =>
    simp only [disjoint, Bool.and_eq_true, beq_iff_eq] at h
    have clash : ∀ s ∈ ss, ∀ c, (g.begins t).testBit c → (g.begins s).testBit c → False := by
      intro s hs c h₁ h₂
      have := congrArg (·.testBit c) h.1
      simp [Nat.testBit_and, h₁, testBit_union.2 ⟨s, hs, h₂⟩] at this
    intro s hs s' hs' hne c hc
    cases hc' : (g.begins s').testBit c with
    | false => rfl
    | true =>
      rcases List.mem_cons.1 hs with h₁ | h₁ <;> rcases List.mem_cons.1 hs' with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hne
      · exact (clash s' h₂ c (h₁ ▸ hc) hc').elim
      · exact (clash s h₁ c (h₂ ▸ hc') hc).elim
      · rw [ih h.2 s h₁ s' h₂ hne c hc] at hc'
        cases hc'

/-! ## The check -/

/-- What the check compares a grammar with. -/
structure Tables (T N : Type) where
  names : List N
  complete : ∀ n, n ∈ names
  /-- The classes that can follow a name. -/
  follow : N → Nat
  choices : Choices T N
  rank : N → Nat
  bound : Nat
  /-- How many steps go through the points of a production. -/
  fuel : Nat

/-- Whether symbols can be told apart by the next token: special ones from each other, and the
others from each other. -/
def apartAt (g : Grammar T N) (hs : List (Sym T N)) : Bool :=
  g.disjoint (hs.filter g.isSpecial) && g.disjoint (hs.filter (!g.isSpecial ·))

/-- Whether the choices at a point are listed. -/
def listedAt (g : Grammar T N) (t : Tables T N) (m : N) (p : Point T N) (hs : List (Sym T N)) :
    Bool :=
  (hs.all fun s =>
    match s with
    | .term u => !g.special u || (t.choices.first m).contains u
      || (g.mask u &&& g.union (hs.filter (· ≠ s))) == 0
    | .node n =>
      let q := p.next s
      subset (g.union q.heads) (t.follow n)
        && (!q.nullable || subset (t.follow m) (t.follow n)))
  && (!p.nullable || subset (g.union hs &&& t.follow m) (t.choices.goesOn m))

/-- Whether a name's production is one that the parser can read, and its choices are listed. -/
def checkName (g : Grammar T N) (t : Tables T N) (m : N) : Bool :=
  let hs := Point.heads [g.rhs m]
  !(g.rhs m).nullable && subset (g.union hs) (g.first m)
    && (hs.all fun s => match s with | .term _ => true | .node n => t.rank n < t.rank m)
    && t.rank m < t.bound
    && match g.points t.fuel m with
      | none => false
      | some ps => ps.all fun p => let hs := p.heads; g.apartAt hs && g.listedAt t m p hs

def check (g : Grammar T N) (t : Tables T N) : Bool := t.names.all (g.checkName t)

variable {g : Grammar T N} {t : Tables T N}

theorem check_name (h : g.check t) (m : N) : g.checkName t m :=
  List.all_eq_true.1 h m (t.complete m)

theorem check_point (h : g.check t) {m : N} {p : Point T N} (hp : g.Reach m p) :
    g.apartAt p.heads ∧ g.listedAt t m p p.heads := by
  have := check_name h m
  simp only [checkName, Bool.and_eq_true] at this
  have := this.2
  split at this
  · cases this
  · rename_i ps hps
    have := List.all_eq_true.1 this p (mem_points hps hp)
    simpa using this

theorem Tables.sound (h : g.check t) : g.Sound t.rank t.bound where
  nonempty n := by
    have := check_name h n
    simp only [checkName, Bool.and_eq_true] at this
    simpa using this.1.1.1.1
  first n s hs c hc := by
    have := check_name h n
    simp only [checkName, Bool.and_eq_true] at this
    refine subset_iff.1 this.1.1.1.2 c (testBit_union.2 ⟨s, ?_, hc⟩)
    simpa [Point.heads, List.mem_eraseDups] using hs
  apart n p hp s hs s' hs' hne hsp := by
    have := (check_point h hp).1
    simp only [apartAt, Bool.and_eq_true] at this
    cases hk : g.isSpecial s with
    | true =>
      exact disjoint_spec this.1 s (by simp [hs, hk]) s' (by simp [hs', ← hsp, hk]) hne
    | false =>
      exact disjoint_spec this.2 s (by simp [hs, hk]) s' (by simp [hs', ← hsp, hk]) hne
  lower n m hm := by
    have := check_name h n
    simp only [checkName, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1.1.2 (.node m)
      (by simpa [Point.heads, List.mem_eraseDups] using hm)
    simpa using this
  bounded n := by
    have := check_name h n
    simp only [checkName, Bool.and_eq_true] at this
    simpa using this.1.2

theorem Tables.listed (h : g.check t) : g.Listed t.choices t.follow where
  inside m p hp n hn s hs x hx := by
    have := (check_point h hp).2
    simp only [listedAt, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 _ hn
    simp only [Bool.and_eq_true] at this
    exact subset_iff.1 this.1 x (testBit_union.2 ⟨s, hs, hx⟩)
  last m p hp n hn hq x hx := by
    have := (check_point h hp).2
    simp only [listedAt, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 _ hn
    simp only [Bool.and_eq_true, hq, Bool.not_true, Bool.false_or] at this
    exact subset_iff.1 this.2 x hx
  ends m p hp hq s hs x hx hf := by
    have := (check_point h hp).2
    simp only [listedAt, Bool.and_eq_true, hq, Bool.not_true, Bool.false_or] at this
    refine subset_iff.1 this.2 x ?_
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨testBit_union.2 ⟨s, hs, hx⟩, hf⟩
  shared m p hp u hu hm s hs hne x hx hx' := by
    have := (check_point h hp).2
    simp only [listedAt, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 _ hm
    simp only [hu, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · simpa using h
    · have h := congrArg (·.testBit x) h
      have hin : s ∈ p.heads.filter (· ≠ .term u) := by simp [hs, hne]
      simp only [Nat.testBit_and, hx', testBit_union.2 ⟨s, hin, hx⟩, Nat.zero_testBit,
        Bool.and_self, Bool.true_eq_false] at h

end Grammar

end Stilt.Grammar
