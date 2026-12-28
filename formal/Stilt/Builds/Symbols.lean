import Stilt.Builds.Foreign

/-!
# The C symbols of foreign functions

Several foreign functions of a package may stand for one function of C. When a string gives its
symbol in any of them, they must agree on what C is passed and what it gives back
(c.foreign-symbols). `wrong` finds the declarations that are errors by comparing each with the
first, so the order of the modules decides which ones they are. It doesn't decide whether there is
one (`wrong_perm`), and with none, all the declarations of the symbol pass C the same
(`wrong_none`, `types_passed`).
-/

namespace Stilt

namespace Builds

/-- The strings that may give a symbol: an identifier of C, in ASCII, and not a name of the
runtime's. -/
def isSymbol (s : Symbol) : Bool :=
  !s.isEmpty && !s.head?.any Char.isDigit && s.all (fun c => c.isAlphanum || c == '_') &&
    !['s', 't', 'i', 'l', 't', '_'].isPrefixOf s

/-- A foreign function that has no E0353: its name, the string after `=`, and its types. -/
structure Declaration where
  name : Symbol
  string : Option Symbol := none
  params : List CTy
  result : CTy := .plain .unit

/-- Its symbol: the string, or its name. -/
def Declaration.symbol (f : Declaration) : Symbol := f.string.getD f.name

/-- What C takes and gives: a number type, `bool` or an address for each parameter, and for the
result, which is none of these when it is `()`. -/
def Declaration.types (f : Declaration) : List (Option Scalar) × Option Scalar :=
  (f.params.map passed, passed f.result)

/-- Whether `f` is an E0354 among its package's declarations, in the order of c.library-header: a
string gives its symbol in one of them, and it doesn't agree with the first. -/
def wrong (fs : List Declaration) (f : Declaration) : Bool :=
  (fs.any fun g => g.symbol == f.symbol && g.string.isSome) &&
    (fs.find? fun g => g.symbol == f.symbol).any fun g => g.types != f.types

/-- **No error means that they all agree** (c.foreign-symbols): of the declarations of each symbol
that a string gives, in any of them, every two have the same types.

Missing from c.foreign-symbols: which function a call then reaches, and what the message says. -/
theorem wrong_none {fs : List Declaration} : (∀ f ∈ fs, wrong fs f = false) ↔
    ∀ h ∈ fs, h.string.isSome → ∀ f ∈ fs, ∀ g ∈ fs, f.symbol = h.symbol → g.symbol = h.symbol →
      f.types = g.types := by
  constructor
  · intro hw h hh hs
    -- Each has the types of the first.
    have key : ∀ f ∈ fs, f.symbol = h.symbol →
        ∃ a, (fs.find? fun g => g.symbol == h.symbol) = some a ∧ a.types = f.types := by
      intro f hf hfs
      have hany : (fs.any fun g => g.symbol == f.symbol && g.string.isSome) = true :=
        List.any_eq_true.2 ⟨h, hh, by simp [hfs, hs]⟩
      have := hw f hf
      rw [wrong, hany, Bool.true_and, hfs] at this
      cases ha : fs.find? fun g => g.symbol == h.symbol with
      | none => exact absurd (List.find?_eq_none.1 ha h hh) (by simp)
      | some a => rw [ha] at this; exact ⟨a, rfl, by simpa using this⟩
    intro f hf g hg hfs hgs
    obtain ⟨a, ha, h₁⟩ := key f hf hfs
    obtain ⟨b, hb, h₂⟩ := key g hg hgs
    rw [ha] at hb
    cases hb
    exact h₁.symm.trans h₂
  · intro hall f hf
    cases hany : fs.any fun g => g.symbol == f.symbol && g.string.isSome with
    | false => rw [wrong, hany, Bool.false_and]
    | true =>
      obtain ⟨h, hh, hs⟩ := List.any_eq_true.1 hany
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      rw [wrong, hany, Bool.true_and]
      cases ha : fs.find? fun g => g.symbol == f.symbol with
      | none => rfl
      | some a =>
        have has : a.symbol = f.symbol := by simpa using List.find?_some ha
        have := hall h hh hs.2 a (List.mem_of_find?_eq_some ha) f hf (has.trans hs.1.symm) hs.1.symm
        simp [this]

/-- **The order of the modules doesn't decide whether there is an error.** -/
theorem wrong_perm {fs gs : List Declaration} (h : fs.Perm gs) :
    (∀ f ∈ fs, wrong fs f = false) ↔ ∀ f ∈ gs, wrong gs f = false := by
  rw [wrong_none, wrong_none]
  simp only [h.mem_iff]

/-- **Declarations with the same types pass C the same**: it holds the arguments of either in the
same way. -/
theorem types_passed {d : Records} {f g : Declaration} (h : f.types = g.types)
    (hf : ∀ t ∈ f.params, CTakes d t) (hg : ∀ t ∈ g.params, CTakes d t) :
    f.params.length = g.params.length ∧ ∀ (i : Nat) t u, f.params[i]? = some t →
      g.params[i]? = some u → ∃ s, Holds d t (.one s) ∧ Holds d u (.one s) := by
  have hp : f.params.map passed = g.params.map passed := congrArg Prod.fst h
  refine ⟨by simpa using congrArg List.length hp, fun i t u ht hu => ?_⟩
  obtain ⟨s, hs, h₁⟩ := (hf t (List.mem_of_getElem? ht)).passed
  obtain ⟨s', hs', h₂⟩ := (hg u (List.mem_of_getElem? hu)).passed
  have := congrArg (·[i]?) hp
  simp only [List.getElem?_map, ht, hu, Option.map_some, Option.some.injEq] at this
  rw [hs, hs'] at this
  cases this
  exact ⟨s, h₁, h₂⟩

/-! ## Examples -/

section Labs

/-- `labs` of C, declared for a number of 32 bits, for one of 64, and by a string. -/
def narrow : Declaration := ⟨['l', 'a', 'b', 's'], none, [.plain (.int .i32)], .plain (.int .i32)⟩
def wide : Declaration := ⟨['l', 'a', 'b', 's'], none, [.plain (.int .i64)], .plain (.int .i64)⟩
def byString : Declaration :=
  ⟨['s', 'i', 'z', 'e'], some ['l', 'a', 'b', 's'], [.plain (.int .i32)], .plain (.int .i32)⟩

/-- The places of the errors. -/
def places (fs : List Declaration) : List Nat :=
  (List.range fs.length).filter fun i => fs[i]?.any (wrong fs)

-- The same three in three orders: each has an error, at the ones that the first disagrees with.
example : places [narrow, wide, byString] = [1] := by decide
example : places [byString, narrow, wide] = [2] := by decide
example : places [wide, narrow, byString] = [1, 2] := by decide
-- Names alone may disagree.
example : places [narrow, wide] = [] := by decide

-- Addresses agree whatever they point at, and never with a number.
example : places [⟨['f'], some ['g'], [.str], .plain .unit⟩,
    ⟨['g'], none, [.ptr (.plain (.int .u8))], .plain .unit⟩,
    ⟨['h'], some ['g'], [.plain (.int .u64)], .plain .unit⟩] = [2] := by decide

example : isSymbol ['S', 'D', 'L', '_', 'I', 'n', 'i', 't'] = true := by decide
example : isSymbol [] = false ∧ isSymbol ['2', 'd'] = false ∧ isSymbol ['a', '-', 'b'] = false ∧
    isSymbol ['s', 't', 'i', 'l', 't', '_', 'x'] = false := by decide

end Labs

end Builds

end Stilt
