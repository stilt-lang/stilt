/-!
# Rows that lack a raise

A function whose row names no `raise` and whose body raises is one mistake, and its callers aren't
at fault (errors.rows-that-lack-a-raise). The bodies are checked again and again, each time
with the rows found to lack a raise, until no more are found. This module proves that:

- `rounds_end`: the checks end, after no more rounds than there are functions, and `rounds_least`:
  what they find is the least set of rows that the paragraph describes, so the order of the bodies
  changes nothing;
- `reported_at_the_cause`: a row that lacks a raise is reported at its own function when the body
  raises by the rows as they are written, and otherwise the calls lead from it to one that is, so
  the cause is always reported, and `callers_not_reported`: the functions in between are not.
-/

namespace Stilt.Recovery.Lacking

abbrev Name := String

/-- A function: whether its row names a `raise`, whether its own code raises an error of a known
type, and the functions that it calls outside every `catch`. -/
structure Fn where
  name : Name
  declares : Bool
  raises : Bool
  calls : List Name

/-- The function that a name is. -/
def find (p : List Fn) (n : Name) : Option Fn := p.find? (·.name == n)

/-- The body raises, by the rows as they are written. -/
def raisesAsWritten (p : List Fn) (f : Fn) : Bool :=
  f.raises || f.calls.any fun g => (find p g).any (·.declares)

/-- The body raises, once the rows in `l` raise the error type too. -/
def raisesWith (p : List Fn) (l : List Name) (f : Fn) : Bool :=
  raisesAsWritten p f || f.calls.any l.contains

/-- One check of every body: the rows that lack a raise, with those found before. -/
def round (p : List Fn) (l : List Name) : List Name :=
  (p.filter fun f => !f.declares && raisesWith p l f).map Fn.name

def rounds (p : List Fn) : Nat → List Name
  | 0 => []
  | n + 1 => round p (rounds p n)

/-- **A row lacks a raise** (errors.rows-that-lack-a-raise): it names none, and the body raises,
by the rows as they are written or through a call of a function whose row lacks one.

Missing from errors.rows-that-lack-a-raise: the methods of traits, and the E0502 of a first check
that the last one doesn't give. A function here says whether it raises, and which functions it
calls. -/
inductive Lacks (p : List Fn) : Name → Prop
  | cause {f} : f ∈ p → f.declares = false → raisesAsWritten p f = true → Lacks p f.name
  | call {f g} : f ∈ p → f.declares = false → g ∈ f.calls → Lacks p g → Lacks p f.name

theorem mem_round {p : List Fn} {l : List Name} {n : Name} : n ∈ round p l ↔
    ∃ f ∈ p, f.name = n ∧ f.declares = false ∧ (raisesAsWritten p f = true ∨ ∃ g ∈ f.calls, g ∈ l) := by
  simp only [round, raisesWith, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨f, ⟨h1, h2, h3⟩, h4⟩ => ⟨f, h1, h4, h2, h3⟩, fun ⟨f, h1, h4, h2, h3⟩ => ⟨f, ⟨h1, h2, h3⟩, h4⟩⟩

theorem round_mono {p : List Fn} {l m : List Name} (h : ∀ n ∈ l, n ∈ m) : ∀ n ∈ round p l, n ∈ round p m := by
  intro n hn
  obtain ⟨f, h1, h2, h3, h4⟩ := mem_round.1 hn
  exact mem_round.2 ⟨f, h1, h2, h3, h4.imp id fun ⟨g, hg, hl⟩ => ⟨g, hg, h g hl⟩⟩

/-- A round keeps what the rounds before it found. -/
theorem rounds_grow (p : List Fn) : ∀ n, ∀ x ∈ rounds p n, x ∈ rounds p (n + 1)
  | 0, _, h => absurd h List.not_mem_nil
  | n + 1, x, h => round_mono (rounds_grow p n) x h

theorem rounds_le {p : List Fn} {n m : Nat} (h : n ≤ m) : ∀ x ∈ rounds p n, x ∈ rounds p m := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun x hx => rounds_grow p _ x (ih x hx)

/-- What the rounds find lacks a raise. -/
theorem lacks_of_mem {p : List Fn} : ∀ {n : Nat} {x : Name}, x ∈ rounds p n → Lacks p x
  | n + 1, x, h => by
    obtain ⟨f, h1, rfl, h3, h4⟩ := mem_round.1 h
    rcases h4 with h4 | ⟨g, hg, hl⟩
    · exact .cause h1 h3 h4
    · exact .call h1 h3 hg (lacks_of_mem hl)

/-- The functions that a set of names has among those of the program. -/
def size (p : List Fn) (l : List Name) : Nat := p.countP fun f => l.contains f.name

/-- A round that finds one more row makes the set larger, so some round of the first ones finds
none. -/
theorem some_round_ends (p : List Fn) (n : Nat) : (∃ m ≤ n, ∀ x ∈ rounds p (m + 1), x ∈ rounds p m) ∨
    n < size p (rounds p (n + 1)) := by
  have step : ∀ k, (∀ x ∈ rounds p (k + 1), x ∈ rounds p k) ∨
      size p (rounds p k) < size p (rounds p (k + 1)) := by
    intro k
    apply Classical.byContradiction
    intro h
    obtain ⟨h1, h2⟩ := not_or.1 h
    refine h1 fun x hx => ?_
    apply Classical.byContradiction
    intro hn
    obtain ⟨f, hf, rfl, _, _⟩ := mem_round.1 (show x ∈ round p (rounds p k) from hx)
    refine h2 ?_
    -- `f` is counted after the round, and not before it.
    have hlt : ∀ {q : List Fn}, f ∈ q → (q.countP fun f => (rounds p k).contains f.name) <
        q.countP fun f => (rounds p (k + 1)).contains f.name := by
      intro q hq
      induction q with
      | nil => cases hq
      | cons g q ih =>
        have hle : (q.countP fun f => (rounds p k).contains f.name) ≤
            q.countP fun f => (rounds p (k + 1)).contains f.name :=
          List.countP_mono_left fun y _ hy => by
            rw [List.contains_iff_mem] at hy ⊢; exact rounds_grow p k _ hy
        simp only [List.countP_cons]
        rcases List.mem_cons.1 hq with rfl | hq
        · have h3 : (rounds p k).contains f.name = false := by simpa using hn
          have h4 : (rounds p (k + 1)).contains f.name = true := by simpa using hx
          rw [h3, h4]; simp only [Bool.false_eq_true, ite_false, ite_true]; omega
        · have := ih hq
          by_cases hg : (rounds p k).contains g.name = true
          · have hg' : (rounds p (k + 1)).contains g.name = true := by
              rw [List.contains_iff_mem] at hg ⊢; exact rounds_grow p k _ hg
            rw [hg, hg']; omega
          · rw [Bool.not_eq_true] at hg
            rw [hg]
            simp only [Bool.false_eq_true, ite_false]
            split <;> omega
    exact hlt hf
  induction n with
  | zero =>
    rcases step 0 with h | h
    · exact .inl ⟨0, Nat.le_refl _, h⟩
    · exact .inr (by omega)
  | succ n ih =>
    rcases ih with ⟨m, hm, h⟩ | ih
    · exact .inl ⟨m, by omega, h⟩
    · rcases step (n + 1) with h | h
      · exact .inl ⟨n + 1, Nat.le_refl _, h⟩
      · exact .inr (by omega)

/-- **The checks end**: after as many rounds as there are functions, one more finds no row. -/
theorem rounds_end (p : List Fn) : ∀ x ∈ rounds p (p.length + 1), x ∈ rounds p p.length := by
  rcases some_round_ends p p.length with ⟨m, hm, h⟩ | h
  · have fixed : ∀ k, ∀ x ∈ rounds p (m + k), x ∈ rounds p m := by
      intro k
      induction k with
      | zero => exact fun _ h => h
      | succ k ih => exact fun x hx => h x (round_mono ih x hx)
    intro x hx
    refine rounds_le hm x (fixed (p.length + 1 - m) x ?_)
    rwa [show m + (p.length + 1 - m) = p.length + 1 by omega]
  · exact absurd (Nat.lt_of_lt_of_le h List.countP_le_length) (Nat.lt_irrefl _)

/-- **What they find is every row that lacks a raise**, and nothing else. -/
theorem rounds_least (p : List Fn) (x : Name) : x ∈ rounds p p.length ↔ Lacks p x := by
  refine ⟨lacks_of_mem, fun h => ?_⟩
  induction h with
  | cause h1 h2 h3 => exact rounds_end p _ (mem_round.2 ⟨_, h1, rfl, h2, .inl h3⟩)
  | call h1 h2 h3 _ ih => exact rounds_end p _ (mem_round.2 ⟨_, h1, rfl, h2, .inr ⟨_, h3, ih⟩⟩)

/-! ## What is reported -/

/-- E0502 is reported in a function's body: its row names no raise, and its body raises an error
of a known type by the rows as they are written. A body that raises only the error type has no
E0502. -/
def Reported (p : List Fn) (n : Name) : Prop :=
  ∃ f ∈ p, f.name = n ∧ f.declares = false ∧ raisesAsWritten p f = true

/-- The calls of a program lead from one function to another. -/
inductive Leads (p : List Fn) : Name → Name → Prop
  | here {n} : Leads p n n
  | call {f g n} : f ∈ p → g ∈ f.calls → Leads p g n → Leads p f.name n

/-- **The cause is always reported**: from a function whose row lacks a raise, the calls lead to
one whose E0502 is reported, itself among them. -/
theorem reported_at_the_cause {p : List Fn} {n : Name} (h : Lacks p n) :
    ∃ m, Leads p n m ∧ Reported p m := by
  induction h with
  | cause h1 h2 h3 => exact ⟨_, .here, _, h1, rfl, h2, h3⟩
  | call h1 _ h3 _ ih => obtain ⟨m, hm, hr⟩ := ih; exact ⟨m, .call h1 h3 hm, hr⟩

/-- **A function at fault only through its calls isn't reported.** -/
theorem callers_not_reported {p : List Fn} (hn : ∀ f ∈ p, ∀ g ∈ p, f.name = g.name → f = g) {f : Fn}
    (hf : f ∈ p) (h : raisesAsWritten p f = false) : ¬Reported p f.name := by
  rintro ⟨g, hg, he, _, hr⟩
  rw [hn g hg f hf he, h] at hr
  cases hr

/-- `read` raises and its row doesn't say so; `load` calls it, and `main` calls `load`. One E0502 is
reported, in `read`, and three rows lack a raise. -/
example : let p : List Fn := [⟨"main", false, false, ["load"]⟩, ⟨"load", false, false, ["read"]⟩,
      ⟨"read", false, true, []⟩]
    rounds p 3 = ["main", "load", "read"] ∧ rounds p 1 = ["read"] ∧
      p.filter (raisesAsWritten p) = [⟨"read", false, true, []⟩] ∧ rounds p 4 = rounds p 3 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  simp [raisesAsWritten, find]

end Stilt.Recovery.Lacking
