/-!
# Duplicate bodies

Two bodies are the same when they are the same construct by construct, with their
parameters and locals numbered in the order they are bound, "so their names never matter"
(docs.same-body). Of the bodies that are the same, each but the first in the program is
W0302, which names the first (docs.duplicate-bodies). This file defines both, for a small
language of bodies, and proves that a renaming of locals that keeps them apart keeps a body
the same (`renamed_same`), that `same` is an equivalence, which "the bodies that are the
same" takes for granted, and what the reports are: one for each body that has the same one
before it, naming the first (`reports_iff`).

Types, literals, modes and format specs would each be one more thing to compare, and the
model has one constructor for whatever refers to a declaration. A body here is compared
whatever its size, where the Reference leaves out the small ones.
-/

namespace Stilt.Names.Copies

/-- A body: a local or parameter by its name, a use of a declaration with its operands, and
a `let`. -/
inductive Body where
  | name (x : String)
  | use (decl : String) (args : List Body)
  | bind (x : String) (value body : Body)
  deriving Repr

/-- A body with its locals numbered in the order they are bound. -/
inductive Numbered where
  | name (n : Nat)
  | free (x : String)
  | use (decl : String) (args : List Numbered)
  | bind (value body : Numbered)
  deriving Repr

/-- The number of a name among those bound, the latest first: the place, from the outside,
of the latest of that name. -/
def place (x : String) : List String → Option Nat
  | [] => none
  | y :: bound => if x = y then some bound.length else place x bound

mutual

/-- A body numbered, under the names bound around it. -/
def number (bound : List String) : Body → Numbered
  | .name x => match place x bound with
      | some n => .name n
      | none => .free x
  | .use d args => .use d (numberAll bound args)
  | .bind x v b => .bind (number bound v) (number (x :: bound) b)

def numberAll (bound : List String) : List Body → List Numbered
  | [] => []
  | b :: bs => number bound b :: numberAll bound bs

end

/-- A function's body under its parameters. -/
structure Fun where
  path : String
  params : List String
  body : Body
  deriving Repr

/-- Two functions have the same body: as many parameters, and one numbered body
(docs.same-body). -/
def Same (f g : Fun) : Prop :=
  f.params.length = g.params.length ∧
    number f.params.reverse f.body = number g.params.reverse g.body

theorem Same.refl (f : Fun) : Same f f := ⟨rfl, rfl⟩
theorem Same.symm {f g : Fun} (h : Same f g) : Same g f := ⟨h.1.symm, h.2.symm⟩
theorem Same.trans {f g h : Fun} (a : Same f g) (b : Same g h) : Same f h :=
  ⟨a.1.trans b.1, a.2.trans b.2⟩

mutual

/-- A body with each local renamed. -/
def rename (r : String → String) : Body → Body
  | .name x => .name (r x)
  | .use d args => .use d (renameAll r args)
  | .bind x v b => .bind (r x) (rename r v) (rename r b)

def renameAll (r : String → String) : List Body → List Body
  | [] => []
  | b :: bs => rename r b :: renameAll r bs

end

theorem place_rename {r : String → String} (hr : ∀ x y, r x = r y → x = y) (x : String)
    (bound : List String) : place (r x) (bound.map r) = place x bound := by
  induction bound with
  | nil => rfl
  | cons y bound ih =>
      simp only [List.map_cons, place, List.length_map, ih]
      by_cases h : x = y
      · simp [h]
      · have : r x ≠ r y := fun e => h (hr x y e)
        simp [h, this]

mutual

/-- Every name that a body uses is bound, by it or around it. -/
def closed (bound : List String) : Body → Bool
  | .name x => (place x bound).isSome
  | .use _ args => closedAll bound args
  | .bind x v b => closed bound v && closed (x :: bound) b

def closedAll (bound : List String) : List Body → Bool
  | [] => true
  | b :: bs => closed bound b && closedAll bound bs

end

mutual

theorem number_rename {r : String → String} (hr : ∀ x y, r x = r y → x = y) :
    ∀ (b : Body) (bound : List String), closed bound b = true →
      number (bound.map r) (rename r b) = number bound b
  | .name x, bound, h => by
      simp only [closed, Option.isSome_iff_exists] at h
      obtain ⟨n, hn⟩ := h
      simp [rename, number, place_rename hr, hn]
  | .use d args, bound, h => by
      simp only [closed] at h
      simp [rename, number, number_renameAll hr args bound h]
  | .bind x v b, bound, h => by
      simp only [closed, Bool.and_eq_true] at h
      have := number_rename hr b (x :: bound) h.2
      simp only [List.map_cons] at this
      simp [rename, number, number_rename hr v bound h.1, this]

theorem number_renameAll {r : String → String} (hr : ∀ x y, r x = r y → x = y) :
    ∀ (bs : List Body) (bound : List String), closedAll bound bs = true →
      numberAll (bound.map r) (renameAll r bs) = numberAll bound bs
  | [], _, _ => rfl
  | b :: bs, bound, h => by
      simp only [closedAll, Bool.and_eq_true] at h
      simp [renameAll, numberAll, number_rename hr b bound h.1,
        number_renameAll hr bs bound h.2]

end

/-- A copy whose parameters and locals have other names is the same body: their names never
matter (docs.same-body).

Missing from docs.same-body: types, literals, modes and format specs, and a change of names
that no one function gives, as `let x; let x` against `let x; let y`. -/
theorem renamed_same {r : String → String} (hr : ∀ x y, r x = r y → x = y) (f : Fun)
    (path : String) (hf : closed f.params.reverse f.body = true) :
    Same f ⟨path, f.params.map r, rename r f.body⟩ := by
  refine ⟨by simp, ?_⟩
  rw [← List.map_reverse, number_rename hr _ _ hf]

/-! ## The reports -/

section

variable {α : Type} (same : α → α → Bool)

/-- The W0302 of a program's bodies, in the order of the program: each body that is the same
as one before it, with the first of those (docs.duplicate-bodies). -/
def reports : List α → List α → List (α × α)
  | _, [] => []
  | seen, b :: bs => match seen.find? (same b) with
      | some a => (b, a) :: reports (seen ++ [b]) bs
      | none => reports (seen ++ [b]) bs

theorem reports_mem {seen bs : List α} {b a : α} :
    (b, a) ∈ reports same seen bs ↔
      ∃ before after, bs = before ++ b :: after ∧ (seen ++ before).find? (same b) = some a := by
  induction bs generalizing seen with
  | nil => simp [reports]
  | cons c bs ih =>
      have rest : (∃ before after, c :: bs = before ++ b :: after ∧
          (seen ++ before).find? (same b) = some a) ↔
          (c = b ∧ seen.find? (same b) = some a) ∨ (b, a) ∈ reports same (seen ++ [c]) bs := by
        rw [ih]
        constructor
        · rintro ⟨before, after, h, hf⟩
          cases before with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at h
              exact .inl ⟨h.1, by simpa using hf⟩
          | cons d before =>
              simp only [List.cons_append, List.cons.injEq] at h
              obtain ⟨rfl, h⟩ := h
              exact .inr ⟨before, after, h, by simpa using hf⟩
        · rintro (⟨rfl, hf⟩ | ⟨before, after, rfl, hf⟩)
          · exact ⟨[], bs, rfl, by simpa using hf⟩
          · exact ⟨c :: before, after, rfl, by simpa using hf⟩
      rw [rest]
      simp only [reports]
      cases hs : seen.find? (same c) with
      | none =>
          simp only
          constructor
          · exact .inr
          · rintro (⟨rfl, h⟩ | h)
            · rw [hs] at h; cases h
            · exact h
      | some d =>
          simp only [List.mem_cons, Prod.mk.injEq]
          refine or_congr_left ⟨?_, ?_⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, hs⟩
          · rintro ⟨rfl, h⟩; rw [hs, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

/-- What a program reports: a body is W0302 when a body before it is the same, and the
report names the first body of the program that is (docs.duplicate-bodies). -/
theorem reports_iff {bs : List α} {b a : α} :
    (b, a) ∈ reports same [] bs ↔
      ∃ before after, bs = before ++ b :: after ∧ before.find? (same b) = some a := by
  simpa using reports_mem same (seen := []) (bs := bs) (b := b) (a := a)

end

/-- "Three copies give two W0302, each naming the first" (docs.duplicate-bodies). -/
example : reports (fun a b : Nat × Nat => a.2 == b.2) []
    [(0, 7), (1, 8), (2, 7), (3, 7)] = [((2, 7), (0, 7)), ((3, 7), (0, 7))] := by decide

/-- One text that calls two functions isn't one body. -/
example : ¬Same ⟨"a.f", ["x"], .use "a.g" [.name "x"]⟩
    ⟨"b.f", ["x"], .use "b.g" [.name "x"]⟩ := by
  rintro ⟨_, h⟩; simp [number, numberAll, place] at h
/-- Two parameters in the other order aren't one body. -/
example : ¬Same ⟨"a.f", ["x", "y"], .use "sub" [.name "x", .name "y"]⟩
    ⟨"a.g", ["y", "x"], .use "sub" [.name "x", .name "y"]⟩ := by
  rintro ⟨_, h⟩; simp [number, numberAll, place] at h

end Stilt.Names.Copies
