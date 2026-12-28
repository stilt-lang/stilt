import Stilt.Builds.Exports

/-!
# What a foreign function takes

Which types C holds and which declared records are C records (c.records), what a `c.Ptr` may point
at and which signatures a foreign function may have (c.types-c-takes, c.foreign-functions).

A record that points at itself is a C record because its fields are, and one of them is a pointer
because the record is. `CRecord` says which answer that has: a set of records that vouch for one
another through their pointers is one of C records. `cRecord_iff`: so the rule holds as it is
written. A record doesn't hold itself in any other way (`Held.not_inside`), since its size would be
larger than itself.
-/

namespace Stilt

namespace Builds

/-- A type, as the signature of a foreign function or a record's field writes it. -/
inductive CTy where
  /-- A type of the language itself. -/
  | plain (τ : Ty)
  /-- `c.Str`. -/
  | str
  /-- `c.Ptr<T>`. -/
  | ptr (t : CTy)
  /-- `Array<T, n>`. -/
  | array (t : CTy) (n : Nat)
  /-- A declared record, by its place among the program's. -/
  | named (r : Nat)

/-- A declared record: how many generics it has, and its fields. -/
structure RecordDecl where
  generics : Nat := 0
  fields : List (String × CTy)

/-- The records that a program declares. -/
abbrev Records := Nat → Option RecordDecl

/-- A **handle type**: a record with no field and no generics (c.records). -/
def Handle (d : Records) (r : Nat) : Prop := d r = some { fields := [] }

/-- The types that a `c.Ptr` may point at, when `P` are the C records (c.types-c-takes). -/
def Pointee (d : Records) (P : Nat → Prop) : CTy → Prop
  | .plain τ => (scalar? τ).isSome ∨ τ = .unit
  | .str => True
  | .ptr t => Pointee d P t
  | .array _ _ => False
  | .named r => P r ∨ Handle d r

/-- How C holds a type, when `P` are the C records that a pointer may point at: a number, a `bool`
or an address, an array of 1 element or more, or a record of 1 field or more and no generics whose
fields C holds, each of less than 2^63 bytes (c.records). -/
inductive Held (d : Records) (P : Nat → Prop) : CTy → CType → Prop where
  | plain {τ : Ty} {s : Scalar} : scalar? τ = some s → Held d P (.plain τ) (.one s)
  | str : Held d P .str (.one .address)
  | ptr {t : CTy} : Pointee d P t → Held d P (.ptr t) (.one .address)
  | array {t : CTy} {c : CType} {n : Nat} : Held d P t c → (CType.array c n).Held →
      Held d P (.array t n) (.array c n)
  | record {r : Nat} {fs : List (String × CTy)} {cs : List CType} : d r = some { fields := fs } →
      cs.length = fs.length →
      (∀ (i : Nat) f c, fs[i]? = some f → cs[i]? = some c → Held d P f.2 c) →
      (CType.record cs).Held → Held d P (.named r) (.record cs)

variable {d : Records} {P Q : Nat → Prop}

theorem Pointee.mono (h : ∀ r, P r → Q r) : {t : CTy} → Pointee d P t → Pointee d Q t
  | .plain _, ht => ht
  | .str, _ => trivial
  | .ptr t, ht => Pointee.mono (t := t) h ht
  | .array _ _, ht => ht.elim
  | .named r, ht => ht.imp (h r) id

theorem Held.mono (h : ∀ r, P r → Q r) {t : CTy} {c : CType} (ht : Held d P t c) :
    Held d Q t c := by
  induction ht with
  | plain hs => exact .plain hs
  | str => exact .str
  | ptr hp => exact .ptr (hp.mono h)
  | array _ hc ih => exact .array ih hc
  | record hd hl _ hc ih => exact .record hd hl ih hc

/-- C holds a type in one way only. -/
theorem Held.unique {t : CTy} {c c' : CType} (h : Held d P t c) (h' : Held d Q t c') : c = c' := by
  induction h generalizing c' with
  | plain hs => cases h' with | plain hs' => rw [hs] at hs'; cases hs'; rfl
  | str => cases h'; rfl
  | ptr _ => cases h'; rfl
  | array _ _ ih => cases h' with | array ht _ => rw [ih ht]
  | record hd hl _ _ ih =>
    cases h' with
    | @record _ fs' cs' hd' hl' hf' _ =>
      rw [hd] at hd'
      cases hd'
      congr 1
      refine List.ext_getElem (hl.trans hl'.symm) fun i h₁ h₂ => ?_
      exact ih i _ _ (List.getElem?_eq_getElem (hl ▸ h₁)) (List.getElem?_eq_getElem h₁)
        (hf' i _ _ (List.getElem?_eq_getElem (hl ▸ h₁)) (List.getElem?_eq_getElem h₂))

/-- All that C holds has a shape that it knows and less than 2^63 bytes. -/
theorem Held.held {t : CTy} {c : CType} (h : Held d P t c) : c.Held := by
  cases h with
  | @plain _ s _ => cases s <;> decide
  | str | ptr _ => decide
  | array _ hc | record _ _ _ hc => exact hc

/-! ## C records -/

/-- A **C record**: one of a set of records whose fields C holds when what they point at is in the
set (c.records). -/
def CRecord (d : Records) (r : Nat) : Prop :=
  ∃ P : Nat → Prop, (∀ q, P q → ∃ c, Held d P (.named q) c) ∧ P r

/-- **The rule holds as it is written**: the C records are the records whose fields C holds, where a
pointer in them may point at a C record, itself among them (c.records). -/
theorem cRecord_iff {r : Nat} : CRecord d r ↔ ∃ c, Held d (CRecord d) (.named r) c := by
  have hto (q : Nat) : CRecord d q → ∃ c, Held d (CRecord d) (.named q) c := by
    rintro ⟨P, hP, hq⟩
    obtain ⟨c, hc⟩ := hP q hq
    exact ⟨c, hc.mono fun q hq => ⟨P, hP, hq⟩⟩
  exact ⟨hto r, fun h => ⟨fun q => ∃ c, Held d (CRecord d) (.named q) c,
    fun q ⟨c, hc⟩ => ⟨c, hc.mono hto⟩, h⟩⟩

/-- The C type that holds `t`, in the program's own terms. -/
def Holds (d : Records) (t : CTy) (c : CType) : Prop := Held d (CRecord d) t c

/-- What makes a record a C record, field by field. -/
theorem cRecord_fields {r : Nat} : CRecord d r ↔ ∃ fs, d r = some { fields := fs } ∧ fs ≠ [] ∧
    ∃ cs : List CType, cs.length = fs.length ∧ size 8 (.record cs) < 2 ^ 63 ∧
      ∀ (i : Nat) f c, fs[i]? = some f → cs[i]? = some c → Holds d f.2 c := by
  rw [cRecord_iff]
  constructor
  · rintro ⟨_, hc⟩
    cases hc with
    | @record _ fs cs hd hl hf hc =>
      refine ⟨fs, hd, ?_, cs, hl, hc.2, hf⟩
      rintro rfl
      cases cs with
      | nil => exact absurd hc.1 (by simp [CType.shaped])
      | cons _ _ => simp at hl
  · rintro ⟨fs, hd, hne, cs, hl, hs, hf⟩
    refine ⟨.record cs, .record hd hl hf ⟨?_, hs⟩⟩
    have hall : ∀ cs' : List CType, (∀ c ∈ cs', c.shaped = true) → shapedAll cs' = true := by
      intro cs' h
      induction cs' with
      | nil => rfl
      | cons c cs' ih =>
        rw [shapedAll, h c List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
        rfl
    rw [CType.shaped, hall cs fun c hc => ?_]
    · cases cs with
      | nil => exact absurd (List.length_eq_zero_iff.1 hl.symm) hne
      | cons _ _ => rfl
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact (hf i _ _ (List.getElem?_eq_getElem (hl ▸ hi)) (List.getElem?_eq_getElem hi)).held.1

/-- `b` stands in `a`: as an element of an array or a field of a record, or in one of these, and
not behind a pointer. -/
inductive Inside (d : Records) : CTy → CTy → Prop where
  | elem {t : CTy} {n : Nat} : Inside d (.array t n) t
  | field {r : Nat} {D : RecordDecl} {f : String × CTy} : d r = some D → f ∈ D.fields →
      Inside d (.named r) f.2
  | trans {a b c : CTy} : Inside d a b → Inside d b c → Inside d a c

theorem Inside.smaller {a b : CTy} (h : Inside d a b) : ∀ {c}, Held d P a c →
    ∃ c', Held d P b c' ∧ sizeOf c' < sizeOf c := by
  induction h with
  | elem =>
    intro c hc
    cases hc with | array ht _ => exact ⟨_, ht, by simp; omega⟩
  | field hd hf =>
    intro c hc
    cases hc with
    | @record _ fs cs hd' hl hall _ =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      have hi' : i < cs.length := hl ▸ hi
      refine ⟨cs[i], hall i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi'), ?_⟩
      have := List.sizeOf_lt_of_mem (List.getElem_mem hi')
      simp only [CType.record.sizeOf_spec]
      omega
  | trans _ _ ih₁ ih₂ =>
    intro c hc
    obtain ⟨c₁, h₁, hs₁⟩ := ih₁ hc
    obtain ⟨c₂, h₂, hs₂⟩ := ih₂ h₁
    exact ⟨c₂, h₂, by omega⟩

/-- **A type that C holds doesn't stand in itself**: a record holds its own kind behind a `c.Ptr`
alone, through an array no more than through a field. -/
theorem Held.not_inside {t : CTy} {c : CType} (h : Held d P t c) : ¬ Inside d t t := fun hi => by
  obtain ⟨c', h', hs⟩ := hi.smaller h
  cases h.unique h'
  omega

/-! ## Signatures -/

/-- The types of a foreign function's parameters: those of c.exported-signatures, `c.Str`, and a
`c.Ptr` of a type that one may point at (c.types-c-takes). -/
def CTakes (d : Records) : CTy → Prop
  | .plain τ => (scalar? τ).isSome
  | .str => True
  | .ptr t => Pointee d (CRecord d) t
  | .array _ _ | .named _ => False

/-- The types of its result: `()` too. -/
def CGives (d : Records) (t : CTy) : Prop := t = .plain .unit ∨ CTakes d t

/-- What C is passed for a type: a number or an address, never the words of a record. -/
def passed : CTy → Option Scalar
  | .plain τ => scalar? τ
  | .str | .ptr _ => some .address
  | .array _ _ | .named _ => none

/-- **C takes one number or one address for each parameter**, which it holds as `passed` says. -/
theorem CTakes.passed {t : CTy} (h : CTakes d t) :
    ∃ s, passed t = some s ∧ Holds d t (.one s) := by
  cases t with
  | plain τ =>
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
    exact ⟨s, hs, .plain hs⟩
  | str => exact ⟨.address, rfl, .str⟩
  | ptr t => exact ⟨.address, rfl, .ptr h⟩
  | array _ _ | named _ => exact h.elim

/-- A type that C holds is one that it takes, but for a record and an array, whose address it
takes instead (c.types-c-takes). -/
theorem Held.taken {t : CTy} {c : CType} (h : Holds d t c) :
    CTakes d t ∨ (∃ r, t = .named r) ∨ ∃ u n, t = .array u n := by
  cases h with
  | plain hs => exact .inl (by simp [CTakes, hs])
  | str => exact .inl trivial
  | ptr hp => exact .inl hp
  | array _ _ => exact .inr (.inr ⟨_, _, rfl⟩)
  | record _ _ _ _ => exact .inr (.inl ⟨_, rfl⟩)

/-- A parameter of a foreign function. -/
structure ForeignParam where
  inout : Bool := false
  escaping : Bool := false
  type : CTy

/-- The signature of a foreign function. `writes` is a result written `-> inout T`. -/
structure ForeignSig where
  generics : Nat := 0
  self : Bool := false
  params : List ForeignParam := []
  result : CTy := .plain .unit
  writes : Bool := false
  row : Row

/-- The part of a signature at which E0353 is reported. -/
inductive ForeignPart where
  | generic (i : Nat)
  | self
  | paramName (i : Nat)
  | paramType (i : Nat)
  | result
  | raises
  | rowVar (v : Name)
  | effect (e : Name)

/-- **What C can't take of a foreign function's signature**: each such part is an E0353
(c.foreign-functions, c.types-c-takes).

Missing from c.foreign-functions: where the item ends, its tree and its tier, and that its name is
its symbol.

Missing from c.types-c-takes: what the message names. -/
def ForeignSig.Refused (d : Records) (s : ForeignSig) : ForeignPart → Prop
  | .generic i => i < s.generics
  | .self => s.self = true
  | .paramName i => ∃ p, s.params[i]? = some p ∧ (p.inout = true ∨ p.escaping = true)
  | .paramType i => ∃ p, s.params[i]? = some p ∧ p.inout = false ∧ p.escaping = false ∧
      ¬ CTakes d p.type
  | .result => s.writes = true ∨ ¬ CGives d s.result
  | .raises => s.row.raise.isSome
  | .rowVar v => v ∈ s.row.vars
  | .effect e => e ∈ s.row.effects

/-- **The signatures that a foreign function may have.** -/
theorem ForeignSig.accepted {s : ForeignSig} : (∀ part, ¬ s.Refused d part) ↔
    s.generics = 0 ∧ s.self = false ∧
      (∀ p ∈ s.params, p.inout = false ∧ p.escaping = false ∧ CTakes d p.type) ∧
      s.writes = false ∧ CGives d s.result ∧
      s.row.raise = none ∧ s.row.vars = [] ∧ s.row.effects = [] := by
  constructor
  · intro h
    refine ⟨?_, by simpa [Refused] using h .self, fun p hp => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.eq_zero_of_not_pos fun h0 => h (.generic 0) h0
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hg := List.getElem?_eq_getElem hi
      have hin : s.params[i].inout = false := by
        cases hb : s.params[i].inout
        · rfl
        · exact absurd ⟨_, hg, .inl hb⟩ (h (.paramName i))
      have hes : s.params[i].escaping = false := by
        cases hb : s.params[i].escaping
        · rfl
        · exact absurd ⟨_, hg, .inr hb⟩ (h (.paramName i))
      exact ⟨hin, hes, Classical.not_not.1 fun hn => h (.paramType i) ⟨_, hg, hin, hes, hn⟩⟩
    · cases hb : s.writes
      · rfl
      · exact absurd (.inl hb) (h .result)
    · exact Classical.not_not.1 fun hn => h .result (.inr hn)
    · simpa [Refused] using h .raises
    · exact List.eq_nil_iff_forall_not_mem.2 fun v hv => h (.rowVar v) hv
    · exact List.eq_nil_iff_forall_not_mem.2 fun e he => h (.effect e) he
  · rintro ⟨hg, hs, hp, hw, hr, hra, hv, he⟩ part hpart
    cases part with
    | generic i => rw [Refused, hg] at hpart; omega
    | self => rw [Refused, hs] at hpart; cases hpart
    | paramName i =>
      obtain ⟨p, hi, h⟩ := hpart
      obtain ⟨h₁, h₂, _⟩ := hp p (List.mem_of_getElem? hi)
      simp [h₁, h₂] at h
    | paramType i =>
      obtain ⟨p, hi, _, _, h⟩ := hpart
      exact h (hp p (List.mem_of_getElem? hi)).2.2
    | result => exact hpart.elim (fun h => by rw [hw] at h; cases h) fun h => h hr
    | raises => rw [Refused, hra] at hpart; cases hpart
    | rowVar v => rw [Refused, hv] at hpart; cases hpart
    | effect e => rw [Refused, he] at hpart; cases hpart

/-- The signature that a C program declares for an exported function, as a foreign one. -/
def Signature.foreign (s : Signature) : ForeignSig where
  generics := s.generics
  params := s.params.map fun p => ⟨p.inout, p.escaping, .plain p.type⟩
  result := .plain s.result
  row := s.row

/-- **What one library exports, another program may declare**: every signature of an exported
function is one that a foreign function may have. -/
theorem Signature.foreign_accepted {s : Signature} (h : s.refused = []) :
    ∀ part, ¬ s.foreign.Refused d part := by
  obtain ⟨hg, hp, hr, hra, hv, he⟩ := s.refused_nil.1 h
  refine ForeignSig.accepted.2 ⟨hg, rfl, ?_, rfl, ?_, hra, hv, he⟩
  · intro p hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨h₁, h₂, h₃⟩ := hp q hq
    exact ⟨h₁, h₂, by simpa [CTakes, cParam] using h₃⟩
  · unfold cResult at hr
    split at hr
    · rename_i hu; exact .inl (congrArg CTy.plain hu)
    · exact .inr (by simpa [Signature.foreign, CTakes, cParam] using hr)

end Builds

end Stilt
