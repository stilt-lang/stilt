import Stilt.Generics
import Stilt.Numbers

/-!
# Value arguments

What a parameter of a function, an impl or a declared type takes as its argument
(generics.value-arguments and generics.value-argument-names): a type parameter takes a type, and a
value parameter `n: T` takes a value of `T`, which is a constant of that type, in its range, or a
value parameter in scope of the same type. An instantiation of the parameters in scope, each by an
argument that it takes, keeps every argument one that its parameter takes, so in an instance a
value parameter stands for a constant of its type.
-/

namespace Stilt

/-- Whether a value argument's value is one of its type: an integer literal out of the type's
range is E0320 (generics.value-arguments). -/
def ValueArg.fits : ValueArg → Bool
  | .int k n => decide (k.Contains n)
  | .bool _ => true

/-- Whether an argument is a value of the type `υ`, where the parameters `ps` are in scope: a
constant of the type that fits it, one of another type being E0311, or a value parameter in scope
of the type (generics.value-arguments). A type there is E0347 (generics.value-argument-names). -/
def Ty.valueOf (ps : List TypeParam) (a υ : Ty) : Bool :=
  match a with
  | .value v => v.type == υ && v.fits
  | .param P => ps.any fun q => q.name == P && q.value == some υ
  | _ => false

/-- Whether an argument is a type at its outermost: no constant, and no value parameter in scope.
Either, where a type parameter takes its argument, is E0347, as in `List<3>` and `List<n>`
(generics.value-argument-names). -/
def Ty.isType (ps : List TypeParam) : Ty → Bool
  | .value _ => false
  | .param P => ps.any fun q => q.name == P && q.value == none
  | _ => true

/-- Whether a parameter takes an argument, where the parameters `ps` are in scope: a value
parameter a value of its type, and a type parameter a type (generics.value-argument-names). -/
def TypeParam.takes (ps : List TypeParam) (p : TypeParam) (a : Ty) : Bool :=
  match p.value with
  | none => a.isType ps
  | some υ => a.valueOf ps υ

section

variable {ps ps' : List TypeParam}

private theorem any_mono {f : TypeParam → Bool} (hs : ∀ p ∈ ps, p ∈ ps') (h : ps.any f = true) :
    ps'.any f = true := by
  obtain ⟨q, hq, hf⟩ := List.any_eq_true.1 h
  exact List.any_eq_true.2 ⟨q, hs q hq, hf⟩

theorem Ty.valueOf_of_types (hs : ∀ p ∈ ps, p ∈ ps') {υ a : Ty} (h : a.valueOf ps υ = true) :
    a.valueOf ps' υ = true := by
  cases a with
  | param P => simp only [Ty.valueOf] at h ⊢; exact any_mono hs h
  | value v => simpa only [Ty.valueOf] using h
  | _ => simp [Ty.valueOf] at h

/-- An argument that a parameter takes, it takes in a scope that has every parameter. -/
theorem TypeParam.takes_of_types (hs : ∀ p ∈ ps, p ∈ ps') {p : TypeParam} {a : Ty}
    (h : p.takes ps a = true) : p.takes ps' a = true := by
  unfold TypeParam.takes at h ⊢
  split at h
  · cases a with
    | param P => simp only [Ty.isType] at h ⊢; exact any_mono hs h
    | value v => simp [Ty.isType] at h
    | _ => rfl
  · exact Ty.valueOf_of_types hs h

variable {s : TySubst}

/-- A value argument, instantiated by arguments that the parameters in scope take, is a value of
the same type where the instance is. -/
theorem Ty.valueOf_substTys (hs : ∀ q ∈ ps, ∃ σ, s.lookup q.name = some σ ∧ q.takes ps' σ = true)
    {υ a : Ty} (h : a.valueOf ps υ = true) : (a.substTys s).valueOf ps' υ = true := by
  cases a with
  | value v => exact h
  | param P =>
    obtain ⟨q, hq, hf⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨σ, hl, ht⟩ := hs q hq
    rw [← hf.1, Ty.substTys, hl, Option.getD_some]
    simpa [TypeParam.takes, hf.2] using ht
  | _ => cases h

/-- An argument that a parameter takes, instantiated by arguments that the parameters in scope
take, is one that it takes where the instance is (generics.value-argument-names). -/
theorem TypeParam.takes_substTys
    (hs : ∀ q ∈ ps, ∃ σ, s.lookup q.name = some σ ∧ q.takes ps' σ = true) {p : TypeParam} {a : Ty}
    (h : p.takes ps a = true) : p.takes ps' (a.substTys s) = true := by
  unfold TypeParam.takes at h ⊢
  split at h
  · cases a with
    | param P =>
      obtain ⟨q, hq, hf⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨σ, hl, ht⟩ := hs q hq
      rw [← hf.1, Ty.substTys, hl, Option.getD_some]
      simpa [TypeParam.takes, hf.2] using ht
    | value v => cases h
    | _ => rfl
  · exact Ty.valueOf_substTys hs h

/-- With no parameter in scope, a value of a type is a constant of that type that fits it. -/
theorem Ty.valueOf_nil {υ a : Ty} (h : a.valueOf [] υ = true) :
    ∃ v, a = .value v ∧ v.type = υ ∧ v.fits = true := by
  cases a with
  | value v =>
    simp only [Ty.valueOf, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨v, rfl, h⟩
  | _ => cases h

end

end Stilt
