import Stilt.Staging.Filled

/-!
# Pattern macros and their uses

A macro is its arms (macros.syntax-declarations). `MacroArm.accepted` gathers what is checked where it
is declared, and `Macro.expand` is a use: the first arm that matches, written with what it
bound. An accepted macro never fails on a use that one of its arms matches
(`accepted_expands`), so a use has two ends only: an expansion, or E0222.
-/

namespace Stilt.Staging

/-- An arm: its group's delimiter and matchers, its trailing block's name if it has one, and its
template (macros.syntax-declarations, macros.patterns). -/
structure MacroArm where
  delim : Delim
  pattern : List Matcher
  trailing : Option String
  template : List Templ

/-- A use's group and its trailing block's contents (macros.uses). -/
structure Use where
  delim : Delim
  trees : List Tree
  block : Option (List Tree)

/-- An arm's matchers, its trailing block's fragment last. -/
def MacroArm.matchers (a : MacroArm) : List Matcher :=
  a.pattern ++ (a.trailing.map fun x => Matcher.frag x .block).toList

/-- What is checked where a macro is declared: its pattern (macros.pattern-checks) and its
template against the pattern (macros.templates). -/
def MacroArm.accepted (a : MacroArm) : Bool :=
  checkAll true a.pattern && distinct a.matchers && checkTemplate a.matchers a.template

/-- What an arm matched of a use, its trailing block with the use's: an arm without one matches
only a use without one, and `( … )` only `( … )` (macros.matching, macros.uses). -/
def MacroArm.run (G : Grammar) (a : MacroArm) (u : Use) : Option (List Found) :=
  if a.delim = u.delim then
    match runAll G a.pattern u.trees, a.trailing, u.block with
    | some (fs, []), none, none => some fs
    | some (fs, []), some x, some b =>
      if G.form .block b then some (fs ++ [.frag x .block [.group .brace b]]) else none
    | _, _, _ => none
  else none

/-- The expansion of a use: the first arm that matches, written with what it bound. No arm that
matches is E0222 (macros.matching, macros.expansion). -/
def expandUse (G : Grammar) (arms : List MacroArm) (u : Use) : Option (List Piece) :=
  match arms.find? fun a => (a.run G u).isSome with
  | none => none
  | some a => (a.run G u).bind fun fs => fillTempls (bindAll a.matchers fs) a.template

theorem FitsAll.append {G : Grammar} {ms ns : List Matcher} {a b : List Tree} {fs gs : List Found}
    (h : FitsAll G ms a fs) (h' : FitsAll G ns b gs) : FitsAll G (ms ++ ns) (a ++ b) (fs ++ gs) := by
  induction ms generalizing a fs with
  | nil => cases h; exact h'
  | cons m ms ih =>
    cases h with
    | cons hm hms => rw [List.append_assoc]; exact .cons hm (ih hms)

/-- What an arm matched fits its matchers. -/
theorem MacroArm.run_fits {G : Grammar} {a : MacroArm} {u : Use} {fs : List Found}
    (h : a.run G u = some fs) : ∃ ts, FitsAll G a.matchers ts fs := by
  unfold MacroArm.run at h
  split at h
  · split at h
    · rename_i gs hr ht _
      cases h
      obtain ⟨ts, _, hf⟩ := runAll_fits _ hr
      exact ⟨ts, by simpa [MacroArm.matchers, ht] using hf⟩
    · rename_i gs x b hr ht _
      split at h
      · rename_i hb
        cases h
        obtain ⟨ts, _, hf⟩ := runAll_fits _ hr
        refine ⟨ts ++ [.group .brace b], ?_⟩
        simp only [MacroArm.matchers, ht, Option.map_some, Option.toList_some]
        exact hf.append (.cons (a := [.group .brace b]) (b := []) (.frag hb) .nil)
      · cases h
    · cases h
  · cases h

/-- **An accepted macro expands every use that it matches** (macros.checked-templates): when each arm
passes the checks of its declaration, a use either matches no arm, or has an expansion in which
each fragment stands as one form of its kind. No use reports an error of the template. -/
theorem accepted_expands {G : Grammar} {arms : List MacroArm} (h : ∀ a ∈ arms, a.accepted = true)
    (u : Use) : (∀ a ∈ arms, a.run G u = none) ∨
      ∃ ps, expandUse G arms u = some ps ∧ allFormed G ps = true := by
  unfold expandUse
  cases hf : arms.find? fun a => (a.run G u).isSome with
  | none =>
    left
    intro a ha
    simpa using List.find?_eq_none.1 hf a ha
  | some a =>
    right
    have hacc := h a (List.mem_of_find?_eq_some hf)
    simp only [MacroArm.accepted, Bool.and_eq_true] at hacc
    obtain ⟨fs, hr⟩ := Option.isSome_iff_exists.1 (by simpa using List.find?_some hf)
    obtain ⟨ts, hfit⟩ := MacroArm.run_fits hr
    obtain ⟨ps, hp, hform⟩ := checked_template_fills hacc.1.2 hacc.2 hfit
    exact ⟨ps, by simp [hr, hp], hform⟩

/-- The arm a use takes is the first that matches it (macros.matching): an arm after it changes
nothing, and one before it that matches takes the use. -/
theorem expand_first {G : Grammar} {before after : List MacroArm} {a : MacroArm} {u : Use}
    (hb : ∀ x ∈ before, x.run G u = none) (ha : (a.run G u).isSome = true) :
    expandUse G (before ++ a :: after) u = expandUse G [a] u := by
  have : (before ++ a :: after).find? (fun a => (a.run G u).isSome) = some a := by
    rw [List.find?_append, List.find?_eq_none.2 fun x hx => by simp [hb x hx]]
    simp [ha]
  simp [expandUse, this, ha]

/-! ## Templates that keep the rules, and templates that don't -/

private abbrev x : Tree := .tok (.lower "x")
private abbrev y : Tree := .tok (.lower "y")
private abbrev z : Tree := .tok (.lower "z")
private abbrev comma : Tree := .tok .comma
private abbrev names (n : String) : Matcher := .rep [.frag n .name] (some .comma) false

/-- `swap`, of macros.hygiene: `($a: name, $b: name)` writes each name where the template puts
it. -/
example : expandUse small [⟨.paren, [.frag "a" .name, .tok .comma, .frag "b" .name], none,
      [.frag "b", .tok (.atom "="), .frag "a"]⟩] ⟨.paren, [x, comma, y], none⟩ =
    some [.form .name [y], .tok (.atom "="), .form .name [x]] := rfl

/-- `($a: expr, $b: expr) => $a * $b` keeps each argument whole: `x - y, z` gives
`(x - y) * z` (macros.expansion). -/
example : expandUse small [⟨.paren, [.frag "a" .expr, .tok .comma, .frag "b" .expr], none,
      [.frag "a", .tok (.atom "*"), .frag "b"]⟩]
      ⟨.paren, [x, .tok (.atom "-"), y, comma, z], none⟩ =
    some [.form .expr [x, .tok (.atom "-"), y], .tok (.atom "*"), .form .expr [z]] := rfl

/-- A template names only fragments that its pattern binds (E0221, macros.templates): `$b` of
`($a: name)` has nothing to write. -/
example : checkTemplate [.frag "a" .name] [.frag "b"] = false ∧
    fillTempls (bindAll [.frag "a" .name] [.frag "a" .name [x]]) [.frag "b"] = none := ⟨rfl, rfl⟩

/-- A fragment is named inside as many repetitions as it was bound in (E0221): `$a` of
`$($a: name),*` alone is every round's, and none's. -/
example : checkTemplate [names "a"] [.frag "a"] = false ∧
    checkTemplate [names "a"] [.rep [.frag "a"] none] = true ∧
    fillTempls (bindAll [names "a"] [.rep [[.frag "a" .name [x]], [.frag "a" .name [y]]]]) [.frag "a"] =
      none := ⟨rfl, rfl, rfl⟩

/-- A fragment bound outside every repetition can't be named inside one (E0221). -/
example : checkTemplate [.frag "a" .name, .tok .semi, names "b"]
      [.rep [.frag "a", .frag "b"] none] = false ∧
    fillTempls (bindAll [.frag "a" .name, .tok .semi, names "b"]
      [.frag "a" .name [x], .tok, .rep [[.frag "b" .name [y]]]]) [.rep [.frag "a", .frag "b"] none] =
      none := ⟨rfl, rfl⟩

/-- The fragments of one repetition come from one repetition of the pattern (E0221): with two,
a use may give them different numbers of rounds, as `x, y; z` does. -/
example : checkTemplate [names "a", .tok .semi, names "b"] [.rep [.frag "a", .frag "b"] none] = false ∧
    fillTempls (bindAll [names "a", .tok .semi, names "b"]
      [.rep [[.frag "a" .name [x]], [.frag "a" .name [y]]], .tok, .rep [[.frag "b" .name [z]]]])
      [.rep [.frag "a", .frag "b"] none] = none := ⟨rfl, rfl⟩

/-- A repetition names a fragment (E0221), or nothing says how many times it runs. -/
example : checkTemplate [names "a"] [.rep [.tok (.atom "0")] (some .comma)] = false := rfl

/-- An arm without a trailing block matches only a use without one, and one written `[ … ]` only
a use written `[ … ]` (macros.matching, macros.uses). -/
example : (MacroArm.run small ⟨.paren, [], none, []⟩ ⟨.paren, [], some []⟩).isNone = true ∧
    (MacroArm.run small ⟨.paren, [], some "b", []⟩ ⟨.paren, [], some []⟩).isSome = true ∧
    (MacroArm.run small ⟨.bracket, [], none, []⟩ ⟨.paren, [], none⟩).isNone = true := ⟨rfl, rfl, rfl⟩

end Stilt.Staging
