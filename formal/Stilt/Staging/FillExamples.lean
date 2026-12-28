import Stilt.Staging.FillTyped

/-!
# Expansions, hygienic and not

`with_tmp!(tmp + 1)`, whose template is `{ let tmp = 100; $e }`: the template's `tmp` is marked,
so the fragment reads the user's `tmp` (macros.hygiene). The same template with its `tmp`
unmarked captures the fragment's name, which `hygienic` rejects. The last example gives the
expansion its type from the template's and the fragment's alone.
-/

namespace Stilt.Staging.FillExamples

private def tmpPlusOne : Expr := .op (.arith .add .i64) [.var "tmp", .int 1]

private def fragments : Fragments := [("$e", tmpPlusOne)]

private def template (tmp : Name) : Expr := .letIn tmp .i64 (.int 100) (.var "$e")

/-- The marked name is the template's own, and the user's `tmp` stays free in the expansion. -/
example : hygienic fragments (template (mark 1 "tmp")) = true ∧
    (fill fragments (template (mark 1 "tmp"))).free "tmp" = true := by decide +kernel

/-- Unmarked, the binding would capture the fragment's name. -/
example : hygienic fragments (template "tmp") = false ∧
    (fill fragments (template "tmp")).free "tmp" = false := by decide +kernel

/-- A pattern, a closure's parameter and a `for` are binders too. -/
example : hygienic fragments (.for "tmp" .i64 (.list .i64 []) (.var "$e")) = false ∧
    hygienic fragments (.closure [⟨.let, "tmp", .i64, none⟩] .i64 Row.pure (.var "$e")) = false ∧
    hygienic fragments (.match (.int 1) .i64 [⟨.bind "tmp", ["tmp"], none, .var "$e"⟩]) = false := by
  decide +kernel

/-- A fragment that the template names twice stands twice, as written (macros.expansion). -/
example : fill fragments (.op (.arith .mul .i64) [.var "$e", .var "$e"]) =
    .op (.arith .mul .i64) [tmpPlusOne, tmpPlusOne] := rfl

/-- `with_tmp!(tmp + 1)` is typed where the user's `tmp` is an `i64`, from the template's type
with `$e` an `i64` and the fragment's. -/
example {D : Decls} {s : RowScope} {fx : Effects} (hwf : Ty.i64.WellFormed s) :
    HasType D s [("tmp", ⟨.i64, false⟩)] fx (fill fragments (template (mark 1 "tmp"))) .i64 := by
  have plus : ∀ fx, HasType D s [("tmp", ⟨.i64, false⟩)] fx tmpPlusOne .i64 := fun fx =>
    .op .arith (.cons (.var rfl) (.refl _) (.cons (.int (by decide)) (.refl _) .nil))
      (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (fun h => by cases h)
  refine expansion_typed (Γh := [("$e", ⟨.i64, false⟩)])
    (.letIn hwf (.int (by decide)) (.refl _) (.var (by
      rw [Ctx.lookup_bind_ne _ _ (by decide +kernel)]; rfl))) (by decide +kernel) ?_ ?_
  · intro z
    simp only [fragments, Ctx.lookup, List.lookup]
    split <;> rfl
  · intro z e b hz hb
    simp only [fragments, Ctx.lookup, List.lookup] at hz hb
    split at hz
    · rename_i h
      rw [h] at hb
      cases hz; cases hb
      exact ⟨plus, plus⟩
    · cases hz

/-- An expansion is the using function's code: a template that prints has no type in a function
whose row holds no `io`, whatever its fragments are (macros.expansion-effects). -/
theorem printing_not_pure {D : Decls} {s : RowScope} {Γ : Ctx} {ρ : Fragments} {τ : Ty} {fx : Effects}
    (hfx : fx.row.io = false) :
    ¬HasType D s Γ fx (fill ρ (.op (.world (.write false true)) [.var "$e"])) τ := by
  intro h
  simp only [fill] at h
  cases h with
  | op _ _ _ _ hio => rw [hio rfl] at hfx; cases hfx

end Stilt.Staging.FillExamples
