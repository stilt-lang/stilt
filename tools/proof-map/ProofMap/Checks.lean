import ProofMap.Collect

/-!
# The checks that the proof uses

`soundness` takes every field of `Program.Accepted`, and its proof may leave some of them
unused: without such a check, the theorem and its proof would be the same, so nothing is
promised of it. What the proof uses of a structure is found by walking every constant behind
it, written or made: a field's projection, or a place in a value of the structure. A proof
that takes the structure apart in one step may use every field, so each counts as used.
-/

open Lean

namespace ProofMap

/-- What the walk has met: the constants, and the fields used. -/
structure Walk where
  seen : NameSet := {}
  fields : NameSet := {}

/-- Walks the constants of the model behind `n`, and keeps the fields of `s` that they use,
where `names` are its fields in order. -/
partial def walkFields (env : Environment) (s : Name) (names : Array Name) (n : Name) :
    StateRefT Walk IO Unit := do
  if (← get).seen.contains n || !inModel env n then return
  modify fun w => { w with seen := w.seen.insert n }
  let use (f : Name) := modify fun w => { w with fields := w.fields.insert f }
  if n == .str s "casesOn" || n == .str s "rec" || n == .str s "recOn" then
    names.forM use
    return
  if names.contains n then
    use n
    return
  let some ci := env.find? n | return
  for e in #[ci.type] ++ (ci.value? (allowOpaque := true)).toArray do
    e.forEachWhere (·.isProj) fun
      | .proj t i _ => if t == s then use names[i]! else pure ()
      | _ => pure ()
  for u in uses env ci do walkFields env s names u

/-- The fields of the structure `s` that the declaration `n` uses, by their projections. -/
def fieldsUsed (env : Environment) (s n : Name) : IO NameSet := do
  let names := (getStructureFields env s).map (s ++ ·)
  let (_, w) ← (walkFields env s names n).run {}
  return w.fields

end ProofMap
