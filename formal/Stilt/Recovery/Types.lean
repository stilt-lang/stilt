import Stilt.Numbers

/-!
# Types with errors

The types that a program with mistakes gives its expressions: those of the calculus, and the
**error type**, alone or inside another type, as `List<Nope>` holds it.

`ETy.Blurs a b` says that `a` is `b` with some of its parts replaced by the error type. It is
the order in which `Stilt.Recovery.Precision` states that no diagnostic arises from the error
type: whatever a program's types are blurred to, it reports nothing it didn't report before.
-/

namespace Stilt.Recovery

/-- A type of a program that may have mistakes. -/
inductive ETy where
  /-- The error type. -/
  | err
  | int (k : IntTy)
  | bool
  | str
  | unit
  | never
  | list (elem : ETy)
  | record (name : Name)
  | variant (name : Name)
  deriving DecidableEq, Repr

namespace ETy

/-- Whether two types are one type, the error type being compatible with every type. -/
def agree : ETy → ETy → Bool
  | .err, _ | _, .err => true
  | .list a, .list b => agree a b
  | .int k, .int l => k == l
  | .bool, .bool | .str, .str | .unit, .unit | .never, .never => true
  | .record a, .record b | .variant a, .variant b => a == b
  | _, _ => false

/-- Whether a value of the first type may stand where the second is expected: `Never` converts
to every type (declarations.never), and any other type is the one expected. -/
def fits : ETy → ETy → Bool
  | .never, _ => true
  | a, b => agree a b

/-- `Blurs a b`: `a` is `b` with some of its parts replaced by the error type. -/
inductive Blurs : ETy → ETy → Prop
  | err (t : ETy) : Blurs .err t
  | refl (t : ETy) : Blurs t t
  | list {a b : ETy} : Blurs a b → Blurs (.list a) (.list b)

theorem Blurs.trans {a b c : ETy} (h : Blurs a b) (h' : Blurs b c) : Blurs a c := by
  induction h generalizing c with
  | err => exact .err _
  | refl => exact h'
  | list _ ih =>
    cases h' with
    | refl => exact .list (ih (.refl _))
    | list h' => exact .list (ih h')

@[simp] theorem agree_err_left (t : ETy) : agree .err t = true := by cases t <;> rfl

@[simp] theorem agree_err_right (t : ETy) : agree t .err = true := by cases t <;> rfl

@[simp] theorem fits_err_left (t : ETy) : fits .err t = true := by simp [fits]

@[simp] theorem fits_err_right (t : ETy) : fits t .err = true := by cases t <;> simp [fits]

@[simp] theorem fits_never (t : ETy) : fits .never t = true := rfl

@[simp] theorem agree_refl (t : ETy) : agree t t = true := by
  induction t <;> simp_all [agree]

/-- Types that agree still agree once parts of them are the error type. -/
theorem agree_mono {a a' b b' : ETy} (ha : Blurs a' a) (hb : Blurs b' b)
    (h : agree a b = true) : agree a' b' = true := by
  induction ha generalizing b b' with
  | err => simp
  | refl a =>
    induction hb generalizing a with
    | err => simp
    | refl => exact h
    | list _ ih =>
      cases a <;> simp_all [agree]
  | list _ ih =>
    cases hb with
    | err => simp
    | refl =>
      cases b <;> simp_all [agree]
      exact ih (.refl _) h
    | list hb => exact ih hb (by simpa [agree] using h)

/-- A value that fits where a type is expected still fits once parts of either are the error
type. -/
theorem fits_mono {a a' b b' : ETy} (ha : Blurs a' a) (hb : Blurs b' b)
    (h : fits a b = true) : fits a' b' = true := by
  by_cases hn : a = .never
  · subst hn
    cases ha with
    | err => simp
    | refl => rfl
  · have h : agree a b = true := by
      cases a <;> simp_all [fits]
    have := agree_mono ha hb h
    cases a' <;> simp_all [fits]

/-- A type is free of the error type when no part of it is one. -/
def Clean : ETy → Prop
  | .err => False
  | .list t => t.Clean
  | _ => True

/-- Between types without errors, agreeing is being the same type. -/
theorem eq_of_agree {a b : ETy} (ha : a.Clean) (hb : b.Clean) (h : agree a b = true) : a = b := by
  induction a generalizing b with
  | err => exact ha.elim
  | list a ih =>
    cases b <;> simp only [agree, Clean, Bool.false_eq_true] at ha hb h
    exact congrArg _ (ih ha hb h)
  | _ => cases b <;> simp_all [agree, Clean]

end ETy

/-! ## Expected types

An expression is checked against the type its place expects, if it expects one. -/

/-- One expectation is another with parts of its type replaced by the error type. A place that
expected nothing may come to expect the error type, as an argument of a call whose function
turned out to have an error does. -/
inductive WantBlurs : Option ETy → Option ETy → Prop
  | nothing : WantBlurs none none
  | type {a b : ETy} : ETy.Blurs a b → WantBlurs (some a) (some b)
  | err : WantBlurs (some .err) none

theorem WantBlurs.refl : ∀ w : Option ETy, WantBlurs w w
  | none => .nothing
  | some t => .type (.refl t)

/-- What the error type is expected in place of. -/
theorem WantBlurs.of_err (w : Option ETy) : WantBlurs (some .err) w := by
  cases w with
  | none => exact .err
  | some t => exact .type (.err t)

/-! ## Lists of types -/

/-- Each type of the first list blurs the one at its place in the second. -/
inductive AllBlur : List ETy → List ETy → Prop
  | nil : AllBlur [] []
  | cons {a b : ETy} {as bs : List ETy} : ETy.Blurs a b → AllBlur as bs → AllBlur (a :: as) (b :: bs)

theorem AllBlur.refl : ∀ ts : List ETy, AllBlur ts ts
  | [] => .nil
  | t :: ts => .cons (.refl t) (.refl ts)

theorem AllBlur.length_eq {as bs : List ETy} (h : AllBlur as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The named types of the first list blur those of the second, name by name: a record's fields,
or the variables in scope. -/
inductive NamedBlur : List (Name × ETy) → List (Name × ETy) → Prop
  | nil : NamedBlur [] []
  | cons {x : Name} {a b : ETy} {as bs : List (Name × ETy)} :
      ETy.Blurs a b → NamedBlur as bs → NamedBlur ((x, a) :: as) ((x, b) :: bs)

theorem NamedBlur.refl : ∀ ts : List (Name × ETy), NamedBlur ts ts
  | [] => .nil
  | (_, t) :: ts => .cons (.refl t) (.refl ts)

/-- A name found in one is found in the other, at a blurred type. -/
theorem NamedBlur.lookup {as bs : List (Name × ETy)} (h : NamedBlur as bs) (x : Name) :
    (as.lookup x = none ∧ bs.lookup x = none) ∨
      ∃ a b, as.lookup x = some a ∧ bs.lookup x = some b ∧ ETy.Blurs a b := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons y a b _ _ hab _ ih =>
    by_cases hx : x = y
    · subst hx
      exact .inr ⟨a, b, by simp, by simp, hab⟩
    · have hne : (x == y) = false := by simp [hx]
      simpa [List.lookup_cons, hne] using ih

/-- Bindings added to both, at blurred types. -/
theorem NamedBlur.zip_append {ts us : List ETy} (h : AllBlur ts us) {as bs : List (Name × ETy)}
    (h' : NamedBlur as bs) : ∀ xs : List Name, NamedBlur (xs.zip ts ++ as) (xs.zip us ++ bs) := by
  induction h with
  | nil => intro xs; simpa using h'
  | cons hab _ ih =>
    intro xs
    cases xs with
    | nil => simpa using h'
    | cons x xs => exact .cons hab (ih xs)

end Stilt.Recovery
