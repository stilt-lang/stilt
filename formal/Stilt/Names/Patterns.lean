import Stilt.Names.Places

/-!
# What a pattern names, and what a member follows

Two places read a name in a way of their own. A pattern names a variant through the type that it
matches, so it needs no `use` and no module's name, and nothing that its module declares or the
prelude holds takes the name (`pattern_variant`). Any other name of a pattern is read as an
expression's is (`pattern_other`). A name that a member follows is read in the type namespace first,
so a prelude type keeps its functions in a module that declares a variant of its name
(`prelude_member`).
-/

namespace Stilt.Names

variable {α : Type}

/-- A variant type that a pattern is matched against, as it is known there: the module that declares
it, and its variants. -/
structure Matched (α : Type) where
  home : ModName
  variants : List (Item α)

/-- What a bare variant name means in a pattern. `t` is the type matched, when it is known to be a
variant type (patterns.variants-by-type). A variant's name is uppercase, so no local has it. -/
def patternName (P : Modules α) (m : Module α) (t : Option (Matched α)) (x : String) : Meaning α :=
  match t.bind fun t => (t.variants.find? (·.name == x)).map fun v => .item t.home v [] with
  | some r => r
  | none => resolve P m [] .value [x]

/-- **A pattern names the variants of the type that it matches**, whatever module declares the type,
whether or not `use` binds that module, and whatever has the name in the pattern's own module or in
the prelude (program.qualified-names, program.prelude-namespaces, patterns.variants-by-type). -/
theorem pattern_variant (P : Modules α) (m : Module α) {t : Matched α}
    (unique : t.variants.Pairwise fun v w => v.name ≠ w.name) {v : Item α} (hv : v ∈ t.variants) :
    patternName P m (some t) v.name = .item t.home v [] := by
  have : t.variants.find? (·.name == v.name) = some v := by
    obtain ⟨a, b, h⟩ := List.append_of_mem hv
    rw [h] at unique ⊢
    refine List.find?_eq_some_iff_append.2 ⟨by simp, a, b, rfl, fun w hw => ?_⟩
    simpa using (List.pairwise_append.1 unique).2.2 w hw v List.mem_cons_self
  simp [patternName, this]

/-- A name that is no variant of the type, or a pattern whose type isn't known, is read as a name of
an expression is. So it names an item of the module or of the prelude, or nothing: another module's
item is named by `m.V`, in a pattern too (patterns.variants-by-type). -/
theorem pattern_other {P : Modules α} {m : Module α} {t : Option (Matched α)} {x : String}
    (h : ∀ u ∈ t, ∀ v ∈ u.variants, v.name ≠ x) :
    patternName P m t x = resolve P m [] .value [x] ∧
      ∀ home i, patternName P m t x = .item home i [] → home = m.name ∨ home = prelude := by
  have he : patternName P m t x = resolve P m [] .value [x] := by
    cases t with
    | none => rfl
    | some u =>
      have : u.variants.find? (·.name == x) = none :=
        List.find?_eq_none.2 fun v hv => by simpa using h u rfl v hv
      simp [patternName, this]
  exact ⟨he, fun home i hi => qualified (he ▸ hi)⟩

/-- **A prelude type keeps its members** in every checked module, whatever the module declares in
the value namespace: `List.new` names a function of the prelude's type beside a variant `List`
(program.prelude-namespaces, declarations.name-lookup). -/
theorem prelude_member {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P) {i : Item α}
    (hi : i ∈ P.items prelude) (ht : i.space = .type) (locals : List String) (s : Space)
    (y : String) (rest : List String) :
    resolve P m locals s (i.name :: y :: rest) = ofItem m.name prelude i (y :: rest) := by
  have : top P m locals .type i.name = some (.item prelude i) :=
    (top_iff hP hm (by simp)).2 (.prelude hi rfl ht)
  simp [resolve, first, this]

/-! ## Examples -/

/-- A module `ebnf` with a variant `Seq`, and a module that declares a variant `Seq` of its own and
imports nothing. -/
def grammars : Modules Unit :=
  [⟨["main"], [⟨"Mine", .type, false, ()⟩, ⟨"Seq", .variant, false, ()⟩], []⟩,
    ⟨["ebnf"], [⟨"Expr", .type, true, ()⟩, ⟨"Seq", .variant, true, ()⟩], []⟩]

/-- `match e { Seq(items) => … }` reads `Seq` as `ebnf.Seq` where `e: ebnf.Expr`, and as the
module's own where the type of `e` isn't known. -/
example :
    let main : Module Unit := ⟨["main"], [⟨"Mine", .type, false, ()⟩,
      ⟨"Seq", .variant, false, ()⟩], []⟩
    let expr : Matched Unit := ⟨["ebnf"], [⟨"Seq", .variant, true, ()⟩]⟩
    patternName grammars main (some expr) "Seq" = .item ["ebnf"] ⟨"Seq", .variant, true, ()⟩ [] ∧
      patternName grammars main none "Seq" = .item ["main"] ⟨"Seq", .variant, false, ()⟩ [] := by
  decide

end Stilt.Names
