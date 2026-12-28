import Stilt.Syntax.Types
import Stilt.Builds.Layout

/-!
# What a library exports

The signatures that an exported function may have, with the C type of each part
(c.exported-signatures), the names that it may have (c.exported-names, c.library-names), and the
guard of a library's header (c.library-header).
-/

namespace Stilt

namespace Builds

/-! ## Signatures -/

/-- The number or `bool` that a type is, as C holds it (c.exported-signatures). -/
def scalar? : Ty → Option Scalar
  | .int .i8 => some .i8
  | .int .i16 => some .i16
  | .int .i32 => some .i32
  | .int .i64 => some .i64
  | .int .u8 => some .u8
  | .int .u16 => some .u16
  | .int .u32 => some .u32
  | .int .u64 => some .u64
  | .float .f32 => some .f32
  | .float .f64 => some .f64
  | .bool => some .bool
  | _ => none

/-- The C type that a header writes for a scalar. -/
def Scalar.cName : Scalar → String
  | .i8 => "int8_t"
  | .i16 => "int16_t"
  | .i32 => "int32_t"
  | .i64 => "int64_t"
  | .u8 => "uint8_t"
  | .u16 => "uint16_t"
  | .u32 => "uint32_t"
  | .u64 => "uint64_t"
  | .f32 => "float"
  | .f64 => "double"
  | .bool => "bool"
  | .address => "void *"

/-- The C type of a parameter of type `τ`, or none when C can't take it. -/
def cParam (τ : Ty) : Option String := (scalar? τ).map Scalar.cName

/-- The C type of a result of type `τ`: `()` is `void`, as a result only. -/
def cResult : Ty → Option String
  | .unit => some "void"
  | τ => cParam τ

/-- A parameter of an exported function. -/
structure ExportParam where
  inout : Bool := false
  escaping : Bool := false
  type : Ty

/-- The signature of an exported function: how many generics it has, its parameters, its result
and its row. -/
structure Signature where
  generics : Nat := 0
  params : List ExportParam := []
  result : Ty
  row : Row

/-- The part of a signature at which E0352 is reported. -/
inductive Part where
  | generic (i : Nat)
  | paramName (i : Nat)
  | paramType (i : Nat)
  | result
  | raises
  | rowVar (v : Name)
  | effect (e : Name)
deriving DecidableEq

/-- What C can't take of the parameter `i`: its mode, at its name, or its type. -/
def ExportParam.refused (i : Nat) (p : ExportParam) : List Part :=
  if p.inout || p.escaping then [.paramName i]
  else if (cParam p.type).isSome then [] else [.paramType i]

/-- What C can't take of a row: every element but `io`. -/
def rowRefused (ρ : Row) : List Part :=
  (if ρ.raise.isSome then [.raises] else []) ++ ρ.vars.map .rowVar ++ ρ.effects.map .effect

/-- The parts of a signature that C can't take, each an E0352 of its own
(c.exported-signatures).

Missing from c.exported-signatures: how a call passes each type. -/
def Signature.refused (s : Signature) : List Part :=
  (List.range s.generics).map .generic ++
    (s.params.zipIdx.flatMap fun p => p.1.refused p.2) ++
    (if (cResult s.result).isSome then [] else [.result]) ++ rowRefused s.row

/-- **The signatures that an exported function may have.** -/
theorem Signature.refused_nil (s : Signature) : s.refused = [] ↔
    s.generics = 0 ∧
      (∀ p ∈ s.params, p.inout = false ∧ p.escaping = false ∧ (cParam p.type).isSome) ∧
      (cResult s.result).isSome ∧ s.row.raise = none ∧ s.row.vars = [] ∧ s.row.effects = [] := by
  have hparam : ∀ (p : ExportParam) i, p.refused i = [] ↔
      p.inout = false ∧ p.escaping = false ∧ (cParam p.type).isSome := by
    intro p i
    unfold ExportParam.refused
    cases p.inout <;> cases p.escaping <;> cases (cParam p.type).isSome <;> simp
  have hparams : (s.params.zipIdx.flatMap fun p => p.1.refused p.2) = [] ↔
      ∀ p ∈ s.params, p.inout = false ∧ p.escaping = false ∧ (cParam p.type).isSome := by
    rw [List.flatMap_eq_nil_iff]
    constructor
    · intro h p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact (hparam _ i).1 (h (s.params[i], i) (by
        rw [List.mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem hi))
    · intro h p hp
      exact (hparam _ _).2 (h _ (List.fst_mem_of_mem_zipIdx hp))
  have hrow : rowRefused s.row = [] ↔
      s.row.raise = none ∧ s.row.vars = [] ∧ s.row.effects = [] := by
    unfold rowRefused
    cases s.row.raise <;> simp
  simp only [Signature.refused, List.append_eq_nil_iff, hparams, hrow, List.map_eq_nil_iff,
    List.range_eq_nil]
  cases (cResult s.result).isSome <;> simp [and_assoc]

/-- C gives every number and `bool` of an exported signature the bytes that Stilt does. -/
theorem scalar?_width {τ : Ty} {s : Scalar} (h : scalar? τ = some s) (w w' : Nat) :
    s ≠ .address ∧ s.size w = s.size w' := by
  unfold scalar? at h
  split at h <;> first | (cases h; exact ⟨by decide, rfl⟩) | cases h

/-! ## Names -/

/-- A name, as its characters. -/
abbrev Symbol := List Char

/-- The beginnings that C keeps for itself, and that a library's own names have
(c.exported-names).

Missing from c.exported-names: the names that it lists, which are a parameter of `taken`. -/
def prefixes : List Symbol :=
  [['_'], ['s', 't', 'i', 'l', 't', '_'], ['l', 't', '_'], ['f', '_'], ['m', '_']]

/-- Whether other code of the C program can mean a name: `listed` are those of `c-names.txt`, the
keywords of C and C++ and what POSIX's headers declare among them. -/
def taken (listed : List Symbol) (s : Symbol) : Bool :=
  listed.contains s || prefixes.any fun p => p.isPrefixOf s

/-- The places of the names that an earlier one is too, each an E0219: the names are those of a
package's exported functions, in the order of c.library-header. -/
def repeated (names : List Symbol) : List Nat :=
  (List.range names.length).filter fun i => (names.take i).contains (names[i]?.getD [])

/-- **A package's exported names are each used once** when none is E0219. -/
theorem repeated_nil {names : List Symbol} : repeated names = [] ↔ names.Nodup := by
  simp only [repeated, List.filter_eq_nil_iff, List.mem_range, List.contains_iff_mem]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij he
    refine h j hj ?_
    rw [List.getElem?_eq_getElem hj, Option.getD_some, ← he]
    exact List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩
  · intro h j hj hm
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at hm
    obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.1 hm
    exact h i j (by omega) hj (by omega) he

/-- A name that a library defines and doesn't export: `stilt_`, 16 digits of a hash of the library,
`_`, and what the name would be (c.library-names).

Missing from c.library-names: the platform's leading `_`, the names that a library uses and doesn't
define, and that two libraries share no value. -/
def hidden (hash name : Symbol) : Symbol :=
  ['s', 't', 'i', 'l', 't', '_'] ++ hash ++ '_' :: name

/-- **No exported name is one that a library hides**, its own or another's. -/
theorem hidden_apart {listed : List Symbol} {s : Symbol} (h : taken listed s = false)
    (hash name : Symbol) : s ≠ hidden hash name := by
  rintro rfl
  simp [taken, prefixes, hidden, List.isPrefixOf] at h

/-- **Two libraries with different hashes hide no name in common**, so a C program links both. -/
theorem hidden_inj {hash hash' name name' : Symbol} (hl : hash.length = hash'.length)
    (h : hidden hash name = hidden hash' name') : hash = hash' ∧ name = name' := by
  simp only [hidden, List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h hl
  exact ⟨h₁, (List.cons.inj h₂).2⟩

/-! ## The guard of a header -/

/-- A byte of a header's guard: a letter in capitals, a digit, or `_` (c.library-header). -/
def guardByte (b : Nat) : Nat :=
  if 48 ≤ b ∧ b ≤ 57 then b
  else if 65 ≤ b ∧ b ≤ 90 then b
  else if 97 ≤ b ∧ b ≤ 122 then b - 32
  else 95

/-- `NAME` in capitals, after a `_` when it starts with a digit. -/
def capitals (name : List Nat) : List Nat :=
  let g := name.map guardByte
  (match g with
    | b :: _ => if 48 ≤ b ∧ b ≤ 57 then [95] else []
    | [] => []) ++ g

/-- A byte with a capital letter made small. -/
def smallByte (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- Whether a name holds only small letters, digits and `_`, so that it is its own capitals in small
letters, and its capitals don't start with `_`, as the guards of C's own headers do. -/
def Plain (name : List Nat) : Prop :=
  (capitals name).map smallByte = name ∧ (capitals name).head? ≠ some 95

instance (name : List Nat) : Decidable (Plain name) := inferInstanceAs (Decidable (_ ∧ _))

/-- The guard of the library of a name's bytes: `NAME_H` for a plain name, and `NAME_`, the digits
of a hash of the name and `_H` for every other (c.library-header).

Missing from c.library-header: all that follows the guard. -/
def guard (hash : List Nat → List Nat) (name : List Nat) : List Nat :=
  capitals name ++ (if Plain name then [] else 95 :: hash name) ++ [95, 72]

/-- Whether a byte stands in a C name: a letter, a digit or `_`. -/
def InName (b : Nat) : Prop := (48 ≤ b ∧ b ≤ 57) ∨ (65 ≤ b ∧ b ≤ 90) ∨ (97 ≤ b ∧ b ≤ 122) ∨ b = 95

/-- A byte of `NAME` is a capital, a digit or `_`. -/
theorem capitals_byte {name : List Nat} {b : Nat} (hb : b ∈ capitals name) :
    InName b ∧ ¬ (97 ≤ b ∧ b ≤ 122) := by
  have hbyte : ∀ b, InName (guardByte b) ∧ ¬ (97 ≤ guardByte b ∧ guardByte b ≤ 122) := fun b => by
    unfold guardByte InName
    (repeat' split) <;> omega
  simp only [capitals, List.mem_append, List.mem_map] at hb
  rcases hb with hb | ⟨a, _, rfl⟩
  · split at hb
    · split at hb
      · simp at hb; subst hb; simp [InName]
      · cases hb
    · cases hb
  · exact hbyte a

/-- **A guard is a C name**: letters, digits and `_`, and no digit first. -/
theorem guard_name {hash : List Nat → List Nat} (hh : ∀ n, ∀ b ∈ hash n, InName b)
    (name : List Nat) : (∀ b ∈ guard hash name, InName b) ∧
      ∃ b bs, guard hash name = b :: bs ∧ ¬ (48 ≤ b ∧ b ≤ 57) := by
  constructor
  · intro b hb
    simp only [guard, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact (capitals_byte hb).1
    · split at hb
      · cases hb
      · rcases List.mem_cons.1 hb with rfl | hb
        · simp [InName]
        · exact hh name b hb
    · simp at hb; rcases hb with rfl | rfl <;> simp [InName]
  · cases name with
    | nil => exact ⟨95, [72], rfl, by omega⟩
    | cons a as =>
      by_cases h : 48 ≤ guardByte a ∧ guardByte a ≤ 57
      · exact ⟨95, _, by simp only [guard, capitals, List.map_cons, h, and_self, ite_true]; rfl,
          by omega⟩
      · exact ⟨guardByte a, _, by simp only [guard, capitals, List.map_cons, h, ite_false]; rfl, h⟩

/-- **Two libraries share a guard only by their hashes**: when both names have one and it is the
same, or when one has a hash of digits alone and the other's name ends with it. -/
theorem guard_shared {hash : List Nat → List Nat} (hl : ∀ n, (hash n).length = 16)
    {a b : List Nat} (h : guard hash a = guard hash b) : a = b ∨
      (¬ Plain a ∧ ¬ Plain b ∧ hash a = hash b) ∨
      (Plain a ∧ ¬ Plain b ∧ ∀ d ∈ hash b, ¬ (97 ≤ d ∧ d ≤ 122)) ∨
      (Plain b ∧ ¬ Plain a ∧ ∀ d ∈ hash a, ¬ (97 ≤ d ∧ d ≤ 122)) := by
  have h := List.append_cancel_right h
  by_cases ha : Plain a <;> by_cases hb : Plain b <;> simp only [ha, hb, ite_true, ite_false] at h
  · refine .inl ?_
    rw [List.append_nil, List.append_nil] at h
    exact ha.1.symm.trans ((congrArg _ h).trans hb.1)
  · refine .inr (.inr (.inl ⟨ha, hb, fun d hd => (capitals_byte (name := a) ?_).2⟩))
    rw [List.append_nil] at h
    rw [h]; simp [hd]
  · refine .inr (.inr (.inr ⟨hb, ha, fun d hd => (capitals_byte (name := b) ?_).2⟩))
    rw [List.append_nil] at h
    rw [← h]; simp [hd]
  · refine .inr (.inl ⟨ha, hb, ?_⟩)
    exact (List.cons.inj (List.append_inj_right' h (by simp [hl]))).2

/-- **A guard that starts with `_` holds a hash**, so it is no guard of C's own, as `_STDINT_H`
is. -/
theorem guard_start {hash : List Nat → List Nat} {name : List Nat} (hn : name ≠ [])
    (h : (guard hash name).head? = some 95) : ¬ Plain name := by
  intro hp
  cases hc : capitals name with
  | nil => exact hn (by rw [← hp.1, hc]; rfl)
  | cons b bs => exact hp.2 (by rw [hc]; simpa [guard, hc] using h)

def bytes (s : List Char) : List Nat := s.map Char.toNat

example : guard (fun _ => []) (bytes ['m', 'y', '_', 'l', '2']) =
    bytes ['M', 'Y', '_', 'L', '2', '_', 'H'] := by decide

/-- `a-` and `A_` have the capitals of `a_`, and `_a` starts as C's own guards do. -/
example : capitals (bytes ['a', '-']) = capitals (bytes ['a', '_']) ∧
    capitals (bytes ['A', '_']) = capitals (bytes ['a', '_']) ∧ Plain (bytes ['a', '_']) ∧
    ¬ Plain (bytes ['a', '-']) ∧ ¬ Plain (bytes ['A', '_']) ∧ ¬ Plain (bytes ['_', 'a']) ∧
    ¬ Plain (bytes ['9', 'l']) := by decide

/-! ## Examples -/

/-- `(s: str, inout n: i64, x: i32) -> Never / raise<str>`: every part but `x` is refused. -/
example : Signature.refused {
      params := [{ type := .str }, { inout := true, type := .int .i64 }, { type := .int .i32 }]
      result := .never
      row := ⟨true, some .str, [], [], none⟩ } =
    [.paramType 0, .paramName 1, .result, .raises] := by decide

example : Signature.refused {
      params := [{ type := .bool }, { type := .float .f32 }]
      result := .unit
      row := ⟨true, none, [], [], none⟩ } = [] := by decide

/-- `()` is a result only. -/
example : cParam .unit = none ∧ cResult .unit = some "void" := ⟨rfl, rfl⟩

example : taken [['i', 'n', 't']] ['i', 'n', 't'] ∧ taken [] ['_', 's'] ∧ taken [] ['f', '_', 'x'] ∧
    taken [['r', 'e', 'a', 'd']] ['r', 'e', 'a', 'd', 's'] = false := by decide

example : repeated [['a'], ['b'], ['a'], ['a']] = [2, 3] := by decide

end Builds

end Stilt
