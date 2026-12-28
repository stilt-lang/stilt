import Stilt.Check.DeclsBasics
import Stilt.Check.ExprTypes

/-!
# Checking the signatures of functions

What `Decls.WellFormed` asks of each function's signature, as computations: where its implicit row
variables are (`FnDecl.ImplicitRows`), where `self` stands (`Decls.Receivers`), the arguments that
its bounds write (`Decls.BoundArgs`) and the member types that its type parameters name
(`Decls.MemberTypes`).
-/

namespace Stilt.Check

/-! ## Implicit row variables -/

/-- Whether a non-escaping parameter whose implicit row variable is `v` is a `let` parameter of
function type whose row holds `v` and no other variable, and no other row of its type holds one. -/
private def implicitParam (p : Param) (v : Name) : Bool :=
  p.mode == .let && (match p.type with
    | .fn _ _ ρ => ρ.vars == [v]
    | _ => false) && p.type.innerRows.all (·.vars.isEmpty)

private theorem implicitParam_iff {p : Param} {v : Name} : implicitParam p v = true ↔
    p.mode = .let ∧ ∃ ps r ρ, p.type = .fn ps r ρ ∧ ρ.vars = [v] ∧
      ∀ σ ∈ p.type.innerRows, σ.vars = [] := by
  unfold implicitParam
  cases p.type <;> simp [and_assoc]

instance (d : FnDecl) : Decidable d.ImplicitRows :=
  decidable_of_iff ((∀ v ∈ d.implicits, v ∈ d.rowParams) ∧ d.implicits.Nodup ∧
    (∀ p ∈ d.params, ∀ v ∈ p.implicit, implicitParam p v = true) ∧
    (∀ v ∈ d.implicits, v ∈ d.row.vars) ∧
    (∀ v ∈ d.implicits, (∀ p ∈ d.params, p.implicit ≠ some v → ∀ σ ∈ p.type.rows, v ∉ σ.vars) ∧
      (∀ σ ∈ d.result.rows, v ∉ σ.vars) ∧ ∀ σ ∈ d.row.rows.tail, v ∉ σ.vars) ∧
    ∀ σ ∈ d.type.rows, (σ.vars.filter (· ∉ d.implicits)).length ≤ 1)
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
        ⟨h₁, h₂, fun p hp v hv => implicitParam_iff.1 (h₃ p hp v hv), h₄, h₅, h₆⟩,
      fun h => ⟨h.listed, h.fresh, fun p hp v hv => implicitParam_iff.2 (h.param p hp v hv), h.own,
        h.elsewhere, h.written⟩⟩

/-! ## `self` -/

/-- Checks where `self` stands (`Decls.Receivers`). -/
def receivers (D : Decls) : Checked D.Receivers := do
  let ⟨types⟩ ← Checked.each (fun i => (D.blockType? i).isSome = true)
    (fun i => s!"the impl block of {i.type} names no type of the program at its parameters") D.impls
  let ⟨functions⟩ ← Checked.each (fun d => ∀ p ∈ d.params, p.name ≠ selfName)
    (fun d => s!"{d.name}, at the top level, takes self") D.functions
  let ⟨later⟩ ← Checked.each (fun i => ∀ d ∈ i.fns, ∀ p ∈ d.params.drop 1, p.name ≠ selfName)
    (fun i => s!"a function of {i.type} takes self after its first parameter") D.impls
  let ⟨first⟩ ← Checked.each
    (fun i => ∀ d ∈ i.fns, ∀ p ∈ d.params.take 1, p.name = selfName → D.blockType? i = some p.type)
    (fun i => s!"a method of {i.type} takes self at another type") D.impls
  return ⟨types, functions, later, first⟩

/-! ## The arguments of bounds -/

/-- What `Decls.BoundArgs` asks of the bound `B` of a type parameter that writes `args`. -/
private def boundArgsOk (D : Decls) (names : List Name) (p : TypeParam) (B : Name)
    (args : List Ty) : Bool :=
  p.bounds.contains B && (D.trait? B).any (fun t => args.length == t.params.length) &&
    args.all fun a => a.params.all names.contains

/-- Checks the arguments that bounds write (`Decls.BoundArgs`). -/
def boundArgs (D : Decls) : Checked D.BoundArgs := do
  let ⟨h⟩ ← Checked.each (fun d : FnDecl => ∀ p ∈ d.typeParams, ∀ Ba ∈ p.args,
      p.argsOf Ba.1 = some Ba.2 →
        boundArgsOk D (d.typeParams.map TypeParam.name) p Ba.1 Ba.2 = true)
    (fun d => s!"a bound of {d.name} writes arguments that its trait's parameters don't take") D.fns
  return ⟨fun d hd p hp B args ha => by
    have hok := h d hd p hp (B, args) (lookup_mem ha) ha
    simp only [boundArgsOk, Bool.and_eq_true, List.contains_iff_mem, Option.any_eq_true, beq_iff_eq,
      List.all_eq_true] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩⟩

/-! ## Member types -/

/-- The ways to read a text as `C.Item`: the text before a `.` and the text after it, at each. -/
private def dotted : List Char → List (List Char × List Char)
  | [] => []
  | c :: cs => (if c = '.' then [([], cs)] else []) ++ (dotted cs).map fun s => (c :: s.1, s.2)

private theorem dotted_mem {b : List Char} : ∀ a : List Char, (a, b) ∈ dotted (a ++ '.' :: b)
  | [] => by simp [dotted]
  | c :: a => by
    simp only [List.cons_append, dotted, List.mem_append, List.mem_map]
    exact .inr ⟨(a, b), dotted_mem a, rfl⟩

/-- What `Decls.MemberTypes` asks of the type parameter `p`, read as `C.Item`. -/
private def memberOk (D : Decls) (d : FnDecl) (p : TypeParam) (C Item : Name) : Bool :=
  d.typeParams.any fun q => q.name == C && (match D.boundsWith q Item with
    | [B] => (D.trait? B).any fun t => (t.params.idxOf? Item).any fun i =>
        (q.argsOf B).any fun args => args[i]? == some (.param p.name)
    | _ => false)

private theorem memberOk_sound {D : Decls} {d : FnDecl} {p : TypeParam} {C Item : Name}
    (h : memberOk D d p C Item = true) :
    ∃ q ∈ d.typeParams, q.name = C ∧ ∃ B t i args, D.boundsWith q Item = [B] ∧
      D.trait? B = some t ∧ t.params.idxOf? Item = some i ∧ q.argsOf B = some args ∧
      args[i]? = some (.param p.name) := by
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hC, h⟩ := h
  split at h
  · rename_i B hB
    simp only [Option.any_eq_true, beq_iff_eq] at h
    obtain ⟨t, ht, i, hi, args, ha, h⟩ := h
    exact ⟨q, hq, hC, B, t, i, args, hB, ht, hi, ha, h⟩
  · cases h

/-- Checks the member types that type parameters name (`Decls.MemberTypes`). -/
def memberTypes (D : Decls) : Checked D.MemberTypes := do
  let ⟨h⟩ ← Checked.each (fun d : FnDecl => ∀ p ∈ d.typeParams, ∀ s ∈ dotted p.name.toList,
      memberOk D d p (String.ofList s.1) (String.ofList s.2) = true)
    (fun d => s!"a member type that {d.name} names is no argument of one bound") D.fns
  return ⟨fun d hd p hp C Item hn => by
    refine memberOk_sound ?_
    have hs := h d hd p hp (C.toList, Item.toList) ?_
    · simpa using hs
    · have : p.name.toList = C.toList ++ '.' :: Item.toList := by
        rw [hn, memberName]; simp
      rw [this]
      exact dotted_mem _⟩

end Stilt.Check
