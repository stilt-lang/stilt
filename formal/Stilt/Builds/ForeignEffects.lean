import Stilt.Names.Repeats

/-!
# The facts of a call of C

Inference reads no C code, so a call of a foreign function adds all that C code may do, less what
the function's `without` clause names (c.effects). A clause is a statement of the program's, so a
limit may hold only because of one: it is trusted (`trusted_iff`). Such a limit is kept when each C
function does no more than its declaration says (`limit_kept`), and the last example is one that
does.
-/

namespace Stilt

namespace Builds

open Names.Repeats (Limit)

/-- What a call of a foreign function would add with no clause: `panic`, `alloc` and `div`, and
every capability when its row holds `io` (c.effects). The others count what Stilt's own code does
with its values, and an `unsafe` block, which C code is no part of. -/
def would (io : Bool) : Limit → Bool
  | .panic | .alloc | .div => true
  | .fs | .net | .clock | .env | .console | .rand | .spawn | .exec => io
  | .overflow | .copy | .locks | .unsafe => false

/-- A program, as inference reads it: the functions that each function names, the foreign ones
among them apart, and the facts that its own code has beside them. Each foreign function has a
row, with `io` or without, and a `without` clause. -/
structure Named where
  names : Nat → List Nat
  foreign : Nat → List Nat
  own : Nat → Limit → Prop := fun _ _ => False
  io : Nat → Bool
  clause : Nat → List Limit := fun _ => []

variable {p : Named}

/-- What a call of the foreign function `f` adds. -/
def Named.adds (p : Named) (f : Nat) (l : Limit) : Prop := would (p.io f) l = true ∧ l ∉ p.clause f

/-- The facts of a function: those of its own code, of the C functions that it names and of every
function that it names. -/
inductive Named.Has (p : Named) : Nat → Limit → Prop
  | own {g : Nat} {l : Limit} : p.own g l → Named.Has p g l
  | foreign {g f : Nat} {l : Limit} : f ∈ p.foreign g → p.adds f l → Named.Has p g l
  | names {g h : Nat} {l : Limit} : h ∈ p.names g → Named.Has p h l → Named.Has p g l

/-- `g` names `h`, itself or through other functions, or is `h`. -/
inductive Named.Reaches (p : Named) : Nat → Nat → Prop
  | refl {g : Nat} : Named.Reaches p g g
  | step {g h k : Nat} : h ∈ p.names g → Named.Reaches p h k → Named.Reaches p g k

theorem Named.has_iff {g : Nat} {l : Limit} :
    p.Has g l ↔ ∃ h, p.Reaches g h ∧ (p.own h l ∨ ∃ f ∈ p.foreign h, p.adds f l) := by
  constructor
  · intro h
    induction h with
    | own h => exact ⟨_, .refl, .inl h⟩
    | foreign hf ha => exact ⟨_, .refl, .inr ⟨_, hf, ha⟩⟩
    | names hn _ ih => obtain ⟨k, hk, h⟩ := ih; exact ⟨k, .step hn hk, h⟩
  · rintro ⟨h, hr, ho⟩
    induction hr with
    | refl => exact ho.elim .own fun ⟨_, hf, ha⟩ => .foreign hf ha
    | step hn _ ih => exact .names hn (ih ho)

/-- A call never adds what C code can't do, whatever its clause names. -/
theorem Named.adds_not {f : Nat} {l : Limit} (h : would (p.io f) l = false) : ¬ p.adds f l :=
  fun ha => by rw [ha.1] at h; cases h

/-- **C code adds none of the facts of Stilt's own code** (c.effects). -/
theorem Named.adds_none (f : Nat) :
    ¬ p.adds f .overflow ∧ ¬ p.adds f .copy ∧ ¬ p.adds f .locks :=
  ⟨p.adds_not rfl, p.adds_not rfl, p.adds_not rfl⟩

/-- The program without its clauses. -/
def Named.untrusting (p : Named) : Named := { p with clause := fun _ => [] }

/-- A limit of a function is **trusted** when it holds only because of a clause. -/
def Named.Trusted (p : Named) (g : Nat) (l : Limit) : Prop := ¬ p.Has g l ∧ p.untrusting.Has g l

/-- **Which limits are trusted** (c.effects): those that hold of a function that reaches a C
function whose clause names them, when the C code could do what the clause denies. So a clause that
names what a call wouldn't add makes nothing trusted. -/
theorem Named.trusted_iff {g : Nat} {l : Limit} : p.Trusted g l ↔ ¬ p.Has g l ∧
    ∃ h, p.Reaches g h ∧ ∃ f ∈ p.foreign h, would (p.io f) l = true ∧ l ∈ p.clause f := by
  have same : ∀ {g h}, p.untrusting.Reaches g h ↔ p.Reaches g h := by
    intro g h
    constructor <;> intro hr <;> induction hr with
      | refl => exact .refl
      | step hn _ ih => exact .step hn ih
  refine and_congr_right fun hn => ⟨fun h => ?_, fun ⟨h, hr, f, hf, hw, _⟩ => ?_⟩
  · obtain ⟨h, hr, ho⟩ := has_iff.1 h
    have hr := same.1 hr
    rcases ho with ho | ⟨f, hf, hw, _⟩
    · exact absurd (has_iff.2 ⟨h, hr, .inl ho⟩) hn
    · refine ⟨h, hr, f, hf, hw, Classical.byContradiction fun hc => hn ?_⟩
      exact has_iff.2 ⟨h, hr, .inr ⟨f, hf, hw, hc⟩⟩
  · exact has_iff.2 ⟨h, same.2 hr, .inr ⟨f, hf, hw, by simp [untrusting]⟩⟩

/-- What a run of a function may do: what its own code does, what the C functions that it names
do, `does`, and what the functions that it names do. -/
inductive Named.Does (p : Named) (does : Nat → Limit → Prop) : Nat → Limit → Prop
  | own {g : Nat} {l : Limit} : p.own g l → Named.Does p does g l
  | foreign {g f : Nat} {l : Limit} : f ∈ p.foreign g → does f l → Named.Does p does g l
  | names {g h : Nat} {l : Limit} : h ∈ p.names g → Named.Does p does h l → Named.Does p does g l

/-- **A limit is kept when C does no more than its declarations say**: no run of a function does
what the function lacks as a fact, when each C function does only what its row and its clause
leave. No check decides that: it is what the program states. -/
theorem Named.limit_kept {does : Nat → Limit → Prop} (honest : ∀ f l, does f l → p.adds f l)
    {g : Nat} {l : Limit} (hn : ¬ p.Has g l) : ¬ p.Does does g l := by
  refine fun hd => hn ?_
  clear hn
  induction hd with
  | own h => exact .own h
  | foreign hf h => exact .foreign hf (honest _ _ h)
  | names hn _ ih => exact .names hn ih

/-! ## Examples -/

section Wrapped

/-- `main`, 0, names 1, which wraps the C function 0. The function has `io` as `io` says. -/
def wrapped (io : Bool) (clause : List Limit) : Named where
  names := fun | 0 => [1] | _ => []
  foreign := fun | 1 => [0] | _ => []
  io := fun _ => io
  clause := fun _ => clause

theorem wrapped_has {io : Bool} {clause : List Limit} {l : Limit} :
    (wrapped io clause).Has 0 l ↔ would io l = true ∧ l ∉ clause := by
  constructor
  · intro h
    cases h with
    | own h => exact h.elim
    | foreign hf _ => cases hf
    | names hn h =>
      obtain rfl := List.mem_singleton.1 hn
      cases h with
      | own h => exact h.elim
      | foreign _ ha => exact ha
      | names hn _ => cases hn
  · exact fun h => .names (h := 1) (by simp [wrapped])
      (.foreign (f := 0) (by simp [wrapped]) h)

-- `without alloc` rejects `main`, through its wrapper, and `without overflow` doesn't.
example : (wrapped false []).Has 0 .alloc ∧ ¬ (wrapped false []).Has 0 .overflow := by
  simp [wrapped_has, would]
-- A capability takes `io`.
example : (wrapped true []).Has 0 .net ∧ ¬ (wrapped false []).Has 0 .net := by
  simp [wrapped_has, would]
-- With `without panic, alloc`, `without alloc` holds, and `div` is still a fact.
example : ¬ (wrapped true [.panic, .alloc]).Has 0 .alloc ∧
    (wrapped true [.panic, .alloc]).Has 0 .div := by simp [wrapped_has, would]
-- Its limit is trusted, and one that no C code could break isn't.
example : (wrapped false [.alloc]).Trusted 0 .alloc ∧ ¬ (wrapped false [.net]).Trusted 0 .net := by
  have h (c : List Limit) : (wrapped false c).untrusting = wrapped false [] := rfl
  simp [Named.Trusted, h, wrapped_has, would]
-- C code that allocates against its clause: the function has no such fact, and its run allocates.
example : ¬ (wrapped false [.alloc]).Has 0 .alloc ∧
    (wrapped false [.alloc]).Does (fun _ l => l = .alloc) 0 .alloc :=
  ⟨by simp [wrapped_has], .names (h := 1) (by simp [wrapped]) (.foreign (f := 0) (by simp [wrapped])
    rfl)⟩

end Wrapped

end Builds

end Stilt
