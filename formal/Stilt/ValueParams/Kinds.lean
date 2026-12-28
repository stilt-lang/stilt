import Stilt.Typing.ValueArgs

/-!
# Types with value arguments

Whether a type as written is one, down to every part (declarations.type-arguments,
generics.value-arguments and generics.value-argument-names): each constructor of the program at as
many arguments as it has parameters, a type where the parameter is a type parameter, and where it
is a value parameter a value of that parameter's type. A type of a generic body is checked once,
with the body's own parameters rigid, and every instance of it, by arguments that those parameters
take, is again a type (`Ty.kinded_substTys`). So nothing is checked again where a function is used.
-/

namespace Stilt

mutual

/-- Whether a type is one where the parameters `ps` are in scope. A name that no declaration
gives is none (E0211). A row holds no type parameter, so its error type is read with none. -/
def Ty.kinded (D : Decls) (ps : List TypeParam) : Ty → Bool
  | .int _ | .float _ | .bool | .str | .unit | .never => true
  | .param P => ps.any fun q => q.name == P && q.value == none
  | .value _ => false
  | .list τ | .set τ | .view τ | .shared τ => τ.kinded D ps
  | .tuple τs => tysKinded D ps τs
  | .map κ τ => κ.kinded D ps && τ.kinded D ps
  | .record R args =>
    match D.record? R with
    | some r => argsKinded D ps r.params args
    | none => false
  | .variant T args =>
    match D.variant? T with
    | some t => argsKinded D ps t.params args
    | none => false
  | .fn qs r ρ => paramTysKinded D ps qs && r.kinded D ps && Row.kinded D ρ

/-- Whether each type of a list is one. -/
def tysKinded (D : Decls) (ps : List TypeParam) : List Ty → Bool
  | [] => true
  | τ :: τs => τ.kinded D ps && tysKinded D ps τs

/-- Whether arguments are ones that parameters take, position by position, as many as there are
parameters: another number is E0300 (generics.value-arguments). -/
def argsKinded (D : Decls) (ps : List TypeParam) : List TypeParam → List Ty → Bool
  | [], [] => true
  | q :: qs, a :: as =>
    (match q.value with
      | none => a.kinded D ps
      | some υ => a.valueOf ps υ) && argsKinded D ps qs as
  | _, _ => false

/-- Whether each type of a list of parameter types is one. -/
def paramTysKinded (D : Decls) (ps : List TypeParam) : List (Mode × Ty) → Bool
  | [] => true
  | (_, τ) :: qs => τ.kinded D ps && paramTysKinded D ps qs

/-- Whether a row's error type is one, with no parameter in scope. -/
def Row.kinded (D : Decls) : Row → Bool
  | ⟨_, some E, _, _, _⟩ => E.kinded D []
  | ⟨_, none, _, _, _⟩ => true

end

/-- Whether a parameter takes an argument that is a type in every part, or a value of its
type. -/
def TypeParam.takesKinded (D : Decls) (ps : List TypeParam) (q : TypeParam) (a : Ty) : Bool :=
  match q.value with
  | none => a.kinded D ps
  | some υ => a.valueOf ps υ

theorem argsKinded_cons {D : Decls} {ps qs : List TypeParam} {q : TypeParam} {a : Ty}
    {as : List Ty} :
    argsKinded D ps (q :: qs) (a :: as) = (q.takesKinded D ps a && argsKinded D ps qs as) := by
  rw [argsKinded]; rfl

/-- A type is one at its outermost, so what a parameter takes in every part it takes. -/
theorem TypeParam.takes_of_kinded {D : Decls} {ps : List TypeParam} {q : TypeParam} {a : Ty}
    (h : q.takesKinded D ps a = true) : q.takes ps a = true := by
  unfold TypeParam.takesKinded at h
  unfold TypeParam.takes
  cases hv : q.value with
  | some υ => simpa only [hv] using h
  | none =>
    simp only [hv] at h ⊢
    cases a with
    | param P => simpa only [Ty.kinded, Ty.isType] using h
    | value v => simp [Ty.kinded] at h
    | _ => rfl

/-- Arguments that parameters take are as many, and each is one that its parameter takes. -/
theorem argsKinded_iff {D : Decls} {ps : List TypeParam} :
    ∀ {qs : List TypeParam} {as : List Ty}, argsKinded D ps qs as = true ↔
      qs.length = as.length ∧ ∀ qa ∈ qs.zip as, qa.1.takesKinded D ps qa.2 = true
  | [], [] => by simp [argsKinded]
  | [], _ :: _ => by simp [argsKinded]
  | _ :: _, [] => by simp [argsKinded]
  | q :: qs, a :: as => by
    rw [argsKinded_cons, Bool.and_eq_true, argsKinded_iff]
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨fun ⟨h, hl, hs⟩ => ⟨hl, h, hs⟩, fun ⟨hl, h, hs⟩ => ⟨h, hl, hs⟩⟩

section

variable {D : Decls} {ps ps' : List TypeParam} {s : TySubst}

/-- The parameters in scope, each instantiated by an argument that it takes in every part. -/
def TySubst.Kinded (D : Decls) (ps ps' : List TypeParam) (s : TySubst) : Prop :=
  ∀ q ∈ ps, ∃ a, s.lookup q.name = some a ∧ q.takesKinded D ps' a = true

theorem Ty.valueOf_kinded (hs : s.Kinded D ps ps') {a υ : Ty} (h : a.valueOf ps υ = true) :
    (a.substTys s).valueOf ps' υ = true :=
  Ty.valueOf_substTys (fun q hq =>
    let ⟨σ, hl, ht⟩ := hs q hq
    ⟨σ, hl, TypeParam.takes_of_kinded ht⟩) h

mutual

/-- A type of a body, instantiated by arguments that the body's parameters take, is a type where
the instance is: each constructor in it keeps its number of arguments, and each argument the kind
that its parameter takes (generics.value-arguments and generics.value-argument-names). -/
theorem Ty.kinded_substTys (hs : s.Kinded D ps ps') :
    ∀ τ : Ty, τ.kinded D ps = true → (τ.substTys s).kinded D ps' = true
  | .int _, _ | .float _, _ | .bool, _ | .str, _ | .unit, _ | .never, _ => rfl
  | .param P, h => by
    simp only [Ty.kinded, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨q, hq, rfl, hv⟩ := h
    obtain ⟨a, hl, ht⟩ := hs q hq
    rw [Ty.substTys, hl, Option.getD_some]
    simpa only [TypeParam.takesKinded, hv] using ht
  | .value _, h => by simp [Ty.kinded] at h
  | .list τ, h | .set τ, h | .view τ, h | .shared τ, h => by
    simp only [Ty.kinded, Ty.substTys] at h ⊢
    exact Ty.kinded_substTys hs τ h
  | .tuple τs, h => by
    simp only [Ty.kinded, Ty.substTys] at h ⊢
    exact tysKinded_substTys hs τs h
  | .map κ τ, h => by
    simp only [Ty.kinded, Ty.substTys, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.kinded_substTys hs κ h.1, Ty.kinded_substTys hs τ h.2⟩
  | .record R args, h => by
    simp only [Ty.kinded, Ty.substTys] at h ⊢
    cases hR : D.record? R with
    | none => simp [hR] at h
    | some r => rw [hR] at h; exact argsKinded_substTys hs r.params args h
  | .variant T args, h => by
    simp only [Ty.kinded, Ty.substTys] at h ⊢
    cases hT : D.variant? T with
    | none => simp [hT] at h
    | some t => rw [hT] at h; exact argsKinded_substTys hs t.params args h
  | .fn qs r ρ, h => by
    simp only [Ty.kinded, Ty.substTys, Bool.and_eq_true] at h ⊢
    exact ⟨⟨paramTysKinded_substTys hs qs h.1.1, Ty.kinded_substTys hs r h.1.2⟩, h.2⟩

theorem tysKinded_substTys (hs : s.Kinded D ps ps') :
    ∀ τs : List Ty, tysKinded D ps τs = true → tysKinded D ps' (substTyList s τs) = true
  | [], _ => rfl
  | τ :: τs, h => by
    simp only [tysKinded, substTyList, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.kinded_substTys hs τ h.1, tysKinded_substTys hs τs h.2⟩

/-- Arguments that parameters take, instantiated, are ones that they take. -/
theorem argsKinded_substTys (hs : s.Kinded D ps ps') :
    ∀ (qs : List TypeParam) (as : List Ty), argsKinded D ps qs as = true →
      argsKinded D ps' qs (substTyList s as) = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [argsKinded] at h
  | _ :: _, [], h => by simp [argsKinded] at h
  | q :: qs, a :: as, h => by
    simp only [substTyList, argsKinded, Bool.and_eq_true] at h ⊢
    refine ⟨?_, argsKinded_substTys hs qs as h.2⟩
    cases hv : q.value with
    | none => simp only [hv] at h ⊢; exact Ty.kinded_substTys hs a h.1
    | some υ => simp only [hv] at h ⊢; exact Ty.valueOf_kinded hs h.1

theorem paramTysKinded_substTys (hs : s.Kinded D ps ps') :
    ∀ qs : List (Mode × Ty), paramTysKinded D ps qs = true →
      paramTysKinded D ps' (substParamTys s qs) = true
  | [], _ => rfl
  | (_, τ) :: qs, h => by
    simp only [paramTysKinded, substParamTys, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.kinded_substTys hs τ h.1, paramTysKinded_substTys hs qs h.2⟩

end

end

/-- Parameters with distinct names, given arguments that they take, are each instantiated by the
argument at its position. -/
theorem TySubst.kinded_zip {D : Decls} {ps' : List TypeParam} :
    ∀ {ps : List TypeParam} {as : List Ty}, (ps.map TypeParam.name).Nodup →
      argsKinded D ps' ps as = true →
        TySubst.Kinded D ps ps' ((ps.map TypeParam.name).zip as)
  | [], _, _, _ => fun _ h => nomatch h
  | _ :: _, [], _, h => by simp [argsKinded] at h
  | p :: ps, a :: as, hnd, h => by
    rw [argsKinded_cons, Bool.and_eq_true] at h
    intro q hq
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨a, by simp, h.1⟩
    · have hne : (q.name == p.name) = false := by
        have := (List.nodup_cons.1 hnd).1
        simp only [beq_eq_false_iff_ne]
        rintro heq
        exact this (heq ▸ List.mem_map_of_mem hq)
      rw [hne]
      exact TySubst.kinded_zip (List.nodup_cons.1 hnd).2 h.2 q hq

end Stilt
