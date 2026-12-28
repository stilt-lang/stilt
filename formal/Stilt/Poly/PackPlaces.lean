import Stilt.Syntax.Types

/-!
# Where a pack may stand

A function may declare several packs, `..Ts`, and a type one, as its last parameter; no trait, no
constructor trait's `Self` and no polymorphic function type declares one (variadics.packs). `errors`
gives the packs that are E0344.

What a type's rule is for is the reading of its arguments: those after the others are the pack's.
`reads_one` proves that a type whose packs aren't errors has one reading of any arguments, and
`two_packs` that one with two packs would have several of two arguments, so that `Two<i64, str>`
wouldn't say which elements are whose.
-/

namespace Stilt.Packs

/-- A parameter among generics: `T`, or a pack `..T`. -/
structure Generic where
  name : Name
  pack : Bool
  deriving DecidableEq, Repr

/-- What declares generics, or a parameter that stands for a constructor. -/
inductive Declarer where
  | function | type | trait | constructorSelf | polyFunctionType
  deriving DecidableEq, Repr

/-- The packs that another parameter follows. -/
def followed : List Generic → List Name
  | [] => []
  | p :: ps => if p.pack && !ps.isEmpty then p.name :: followed ps else followed ps

/-- The packs that are E0344 (variadics.packs). -/
def errors (d : Declarer) (ps : List Generic) : List Name :=
  match d with
  | .function => []
  | .type => followed ps
  | .trait | .constructorSelf | .polyFunctionType => (ps.filter (·.pack)).map (·.name)

/-- `Reads ps as s`: `s` gives each parameter its arguments, in order: one to a type parameter, and
zero or more to a pack. -/
inductive Reads : List Generic → List Ty → List (List Ty) → Prop
  | nil : Reads [] [] []
  | one {n : Name} {a : Ty} {ps : List Generic} {as : List Ty} {s : List (List Ty)} :
      Reads ps as s → Reads (⟨n, false⟩ :: ps) (a :: as) ([a] :: s)
  | pack {n : Name} {ps : List Generic} {as : List Ty} {s : List (List Ty)} (ts : List Ty) :
      Reads ps as s → Reads (⟨n, true⟩ :: ps) (ts ++ as) (ts :: s)

theorem reads_last {n : Name} {as : List Ty} {s : List (List Ty)} (h : Reads [⟨n, true⟩] as s) : s = [as] := by
  generalize hp : [(⟨n, true⟩ : Generic)] = ps at h
  cases h with
  | nil => cases hp
  | one _ => cases hp
  | pack ts h => cases hp; cases h; simp

/-- **A type's arguments have one reading** (variadics.packs): with at most one pack, the last
parameter, the arguments after the others are the pack's. -/
theorem reads_one : ∀ {ps : List Generic} {as : List Ty} {s s' : List (List Ty)}, errors .type ps = [] →
    Reads ps as s → Reads ps as s' → s = s'
  | [], _, _, _, _, .nil, .nil => rfl
  | ⟨_, false⟩ :: _, _, _, _, h, .one h₁, .one h₂ => by
    rw [reads_one (by simpa [errors, followed] using h) h₁ h₂]
  | [⟨_, true⟩], _, _, _, _, h₁, h₂ => (reads_last h₁).trans (reads_last h₂).symm
  | ⟨_, true⟩ :: _ :: _, _, _, _, h, _, _ => by simp [errors, followed] at h

/-- A type is given as many arguments as it has parameters, or more, or one less, where the last is a
pack: then they have a reading. -/
theorem reads_some : ∀ {ps : List Generic} {as : List Ty}, errors .type ps = [] →
    (as.length = ps.length ∨ (∃ p ∈ ps, p.pack = true) ∧ ps.length ≤ as.length + 1) → ∃ s, Reads ps as s
  | [], as, _, h => by
    rcases h with h | ⟨⟨_, h, _⟩, _⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero h; exact ⟨[], .nil⟩
    · cases h
  | [⟨n, true⟩], as, _, _ => ⟨[as], by simpa using Reads.pack (n := n) as .nil⟩
  | ⟨_, true⟩ :: _ :: _, _, h, _ => by simp [errors, followed] at h
  | ⟨n, false⟩ :: ps, [], _, h => by
    rcases h with h | ⟨⟨p, hp, hq⟩, h⟩
    · cases h
    · obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by simp at h; simpa using h)
      simp only [List.mem_singleton] at hp
      rw [hp] at hq; cases hq
  | ⟨n, false⟩ :: ps, a :: as, he, h => by
    have h' : as.length = ps.length ∨ (∃ p ∈ ps, p.pack = true) ∧ ps.length ≤ as.length + 1 := by
      rcases h with h | ⟨⟨p, hp, hq⟩, h⟩
      · exact .inl (by simpa using h)
      · refine .inr ⟨⟨p, ?_, hq⟩, by simpa using h⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · cases hq
        · exact hp
    obtain ⟨s, hs⟩ := reads_some (by simpa [errors, followed] using he) h'
    exact ⟨[a] :: s, .one hs⟩

/-- **Two packs would leave the arguments without one reading**: wherever a second pack follows the
first, some arguments have two. -/
theorem two_packs {p q : Name} {ps qs rs : List Generic} : ∃ (as : List Ty) (s s' : List (List Ty)),
    Reads (ps ++ ⟨p, true⟩ :: qs ++ ⟨q, true⟩ :: rs) as s ∧ Reads (ps ++ ⟨p, true⟩ :: qs ++ ⟨q, true⟩ :: rs) as s' ∧
      s ≠ s' := by
  -- Each parameter but the two packs takes `i64`, a pack none.
  have fill : ∀ l : List Generic, ∃ as s, Reads l as s := by
    intro l
    induction l with
    | nil => exact ⟨[], [], .nil⟩
    | cons g l ih =>
      obtain ⟨as, s, h⟩ := ih
      obtain ⟨n, b⟩ := g
      cases b
      · exact ⟨.i64 :: as, _, .one h⟩
      · exact ⟨as, _, .pack [] h⟩
  -- What stands between the packs takes `n` times `i64`, wherever the reading starts.
  have between : ∀ (l : List Generic) {as : List Ty} {s : List (List Ty)}, (Reads (⟨q, true⟩ :: rs) as s) →
      ∃ n t, Reads (l ++ ⟨q, true⟩ :: rs) (List.replicate n .i64 ++ as) (t ++ s) ∧
        ∀ {as' : List Ty} {s' : List (List Ty)}, Reads (⟨q, true⟩ :: rs) as' s' →
          Reads (l ++ ⟨q, true⟩ :: rs) (List.replicate n .i64 ++ as') (t ++ s') := by
    intro l as s h
    induction l with
    | nil => exact ⟨0, [], h, fun h => h⟩
    | cons g l ih =>
      obtain ⟨n, t, h₁, h₂⟩ := ih
      obtain ⟨m, b⟩ := g
      cases b
      · exact ⟨n + 1, [.i64] :: t, .one h₁, fun h => .one (h₂ h)⟩
      · exact ⟨n, [] :: t, .pack [] h₁, fun h => .pack [] (h₂ h)⟩
  have before : ∀ (l r : List Generic) {as : List Ty} {s s' : List (List Ty)}, Reads r as s → Reads r as s' → s ≠ s' →
      ∃ as₁ s₁ s₁', Reads (l ++ r) as₁ s₁ ∧ Reads (l ++ r) as₁ s₁' ∧ s₁ ≠ s₁' := by
    intro l r as s s' h h' hne
    induction l with
    | nil => exact ⟨as, s, s', h, h', hne⟩
    | cons g l ih =>
      obtain ⟨as₁, s₁, s₁', h₁, h₂, h₃⟩ := ih
      obtain ⟨m, b⟩ := g
      cases b
      · exact ⟨.i64 :: as₁, _, _, .one h₁, .one h₂, fun h => h₃ (List.cons.inj h).2⟩
      · exact ⟨as₁, _, _, .pack [] h₁, .pack [] h₂, fun h => h₃ (List.cons.inj h).2⟩
  obtain ⟨as, s, hr⟩ := fill rs
  obtain ⟨n, t, h₁, h₂⟩ := between qs (.pack (n := q) [.i64] hr)
  have h₀ := h₂ (.pack (n := q) [] hr)
  have e : List.replicate n Ty.i64 ++ ([.i64] ++ as) = [.i64] ++ (List.replicate n .i64 ++ ([] ++ as)) := by
    rw [← List.append_assoc, ← List.replicate_succ', List.replicate_succ]; rfl
  have := before ps (⟨p, true⟩ :: qs ++ ⟨q, true⟩ :: rs) (.pack (n := p) [] h₁)
    (by rw [List.nil_append, e]; exact .pack (n := p) [.i64] h₀) (by simp)
  simpa [List.append_assoc] using this

/-! ## Examples -/

def ts : Generic := ⟨"Ts", true⟩
def us : Generic := ⟨"Us", true⟩
def u : Generic := ⟨"U", false⟩

/-- `type Two<..Ts, ..Us>` and `type Early<..Ts, U>` are E0344, `type Row<U, ..Ts>` isn't, and neither
is a function of two packs. `trait Packed<..Ts>` and `fn<..Ts>((..Ts)) -> i64` are. -/
example : errors .type [ts, us] = ["Ts"] := by decide
example : errors .type [ts, u] = ["Ts"] := by decide
example : errors .type [u, ts] = [] := by decide
example : errors .function [ts, us] = [] := by decide
example : errors .trait [ts] = ["Ts"] := by decide
example : errors .polyFunctionType [ts] = ["Ts"] := by decide

/-- `Row<i64, str, bool>` for `type Row<U, ..Ts>` gives `U` the `i64`, and `Ts` the other two. -/
example : Reads [u, ts] [.i64, .str, .bool] [[.i64], [.str, .bool]] := .one (.pack [.str, .bool] .nil)

end Stilt.Packs
