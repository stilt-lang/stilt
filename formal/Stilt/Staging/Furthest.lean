import Stilt.Staging.Stops
import Stilt.Staging.Uses

/-!
# The token of a use that no arm matches

A use that no arm matches is E0222, at the furthest token that any arm reached. Its message says what
the first arm that reached it expected there, and names the first of several things that this arm tried
(macros.matching). `report` finds that token as an implementation does: it goes through the arms in
order, keeps one stop, and replaces it only with a stop that is further.

`furthest`: for an accepted macro, a use that no arm matches always has such a token. What `report`
gives is the first stop there of the first arm that has one, no arm has a further one, the arm takes
every token before it, and what it expects there isn't what the user wrote.
-/

namespace Stilt.Staging

/-- The tokens after a use's group: those of its trailing block. -/
def Use.after (u : Use) : List Flat :=
  match u.block with
  | some b => flatAll [.group .brace b]
  | none => []

/-- The tokens of a use, after its path. -/
def Use.flat (u : Use) : List Flat := .opener u.delim :: (flatAll u.trees ++ .closer u.delim :: u.after)

section

variable (G : Grammar)

/-- The stops of an arm in a use: at the group's opening delimiter, in it, at its end, or at the
trailing block. A block that is missing is expected at the group's last token. -/
def MacroArm.stops (a : MacroArm) (u : Use) : List Stop :=
  let e := .closer u.delim :: u.after
  if a.delim = u.delim then
    stopsAll G a.pattern e u.trees ++
      match runAll G a.pattern u.trees with
      | none => []
      | some (_, t :: left) => [(flatAll (t :: left) ++ e, .closer a.delim)]
      | some (_, []) =>
        match a.trailing, u.block with
        | none, none => []
        | some _, some b => if G.form .block b then [] else [(u.after, .form .block)]
        | some _, none => [(e, .trailing)]
        | none, some _ => [(u.after, .done)]
  else [(u.flat, .opener a.delim)]

/-- What an arm expects after the tokens `pre` of a use. -/
inductive MacroArm.Expects (a : MacroArm) : List Flat → Want → Prop
  | opener : a.Expects [] (.opener a.delim)
  | inside {pre : List Flat} {w : Want} :
      Staging.Expects G a.pattern pre w → a.Expects (.opener a.delim :: pre) w
  | closer {ts : List Tree} {fs : List Found} :
      FitsAll G a.pattern ts fs → a.Expects (.opener a.delim :: flatAll ts) (.closer a.delim)
  | trailing {ts : List Tree} {fs : List Found} : FitsAll G a.pattern ts fs → a.trailing.isSome = true →
      a.Expects (.opener a.delim :: flatAll ts) .trailing
  | block {ts : List Tree} {fs : List Found} : FitsAll G a.pattern ts fs → a.trailing.isSome = true →
      a.Expects (.opener a.delim :: (flatAll ts ++ [.closer a.delim])) (.form .block)
  | done {ts : List Tree} {fs : List Found} : FitsAll G a.pattern ts fs → a.trailing = none →
      a.Expects (.opener a.delim :: (flatAll ts ++ [.closer a.delim])) .done

/-- Keeps a stop until one is further, with fewer tokens left. -/
def furtherOf : Option Stop → Stop → Option Stop
  | none, s => some s
  | some f, s => if s.1.length < f.1.length then some s else some f

/-- Where E0222 is reported, and what its message says is expected: the arms in order, and the stops of
each in order. -/
def report (arms : List MacroArm) (u : Use) : Option Stop := (arms.flatMap (·.stops G u)).foldl furtherOf none

end

variable {G : Grammar}

/-! ## The stops of an arm -/

/-- An arm stops only where what it expects isn't there, past tokens that it takes. -/
theorem MacroArm.stops_sound {a : MacroArm} {u : Use} {s : Stop} (h : s ∈ a.stops G u) :
    ∃ pre, u.flat = pre ++ s.1 ∧ a.Expects G pre s.2 ∧ ¬s.2.Stands G s.1 := by
  unfold MacroArm.stops at h
  dsimp only at h
  split at h
  · rename_i hd
    rcases List.mem_append.1 h with h | h
    · obtain ⟨pre, hl, hx, hn⟩ := stopsAll_sound _ _ (.closer _ _) s h
      exact ⟨.opener a.delim :: pre, by simp [Use.flat, hl, hd], .inside hx, hn⟩
    · split at h
      · simp at h
      · rename_i t left hr
        cases List.mem_singleton.1 h
        obtain ⟨b, hb, hf⟩ := runAll_fits _ hr
        refine ⟨.opener a.delim :: flatAll b, by simp [Use.flat, hb, hd, flatAll_append], .closer hf, ?_⟩
        cases t <;> simp [Want.Stands, flatAll, Tree.flat]
      · rename_i hr
        obtain ⟨b, hb, hf⟩ := runAll_fits _ hr
        rw [List.append_nil] at hb
        subst hb
        split at h
        · simp at h
        · rename_i x c ht hu
          split at h
          · simp at h
          · rename_i hform
            cases List.mem_singleton.1 h
            refine ⟨_, by simp [Use.flat, hd], .block hf (by simp [ht]), ?_⟩
            rintro ⟨as, r, hl, ha⟩
            replace hl : flatAll [.group .brace c] ++ [] = flatAll as ++ r := by
              rw [← hl, List.append_nil, Use.after, hu]
            obtain ⟨c', hc⟩ := flat_prefix _ as [.group .brace c] r [] (Nat.le_refl _) (by simp [Closed]) hl.symm
            have h1 := G.accepts_one (k := .block) rfl ha
            rcases as with _ | ⟨t, _ | ⟨t', as⟩⟩
            · simp at h1
            · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
              rw [← hc.1] at ha
              exact hform ha
            · simp at h1
        · rename_i x ht hu
          cases List.mem_singleton.1 h
          exact ⟨_, by simp [Use.flat, hd], .trailing hf (by simp [ht]), by simp [Want.Stands, Use.after, hu]⟩
        · rename_i c ht hu
          cases List.mem_singleton.1 h
          exact ⟨_, by simp [Use.flat, hd], .done hf ht, by simp [Want.Stands, Use.after, hu, flatAll, Tree.flat]⟩
  · rename_i hd
    cases List.mem_singleton.1 h
    exact ⟨[], rfl, .opener, by simpa [Want.Stands, Use.flat] using Ne.symm hd⟩

/-- An accepted arm that doesn't match a use has a stop in it. -/
theorem MacroArm.stops_of_none {a : MacroArm} {u : Use} (ha : a.accepted = true) (h : a.run G u = none) :
    a.stops G u ≠ [] := by
  simp only [MacroArm.accepted, Bool.and_eq_true] at ha
  unfold MacroArm.run at h
  unfold MacroArm.stops
  dsimp only
  split
  · rename_i hd
    rw [ite_eq_left hd] at h
    cases hr : runAll G a.pattern u.trees with
    | none =>
      refine fun hnil => stopsAll_of_none a.pattern ha.1.1 ?_ (fun fs rest hr' => ?_) (List.append_eq_nil_iff.1 hnil).1
      · intro hp; simp [hp, runAll] at hr
      · rw [hr] at hr'; cases hr'
    | some p =>
      obtain ⟨fs, _ | ⟨t, left⟩⟩ := p
      · rw [hr] at h
        cases ht : a.trailing <;> cases hu : u.block <;> simp_all
      · simp
  · simp

/-! ## The furthest stop, and its first arm -/

theorem foldl_furtherOf : ∀ (l : List Stop) (f : Stop), ∃ l₁ s l₂, f :: l = l₁ ++ s :: l₂ ∧
    l.foldl furtherOf (some f) = some s ∧ (∀ x ∈ l₁, s.1.length < x.1.length) ∧ ∀ x ∈ l₂, s.1.length ≤ x.1.length
  | [], f => ⟨[], f, [], rfl, rfl, by simp, by simp⟩
  | g :: l, f => by
    rw [List.foldl_cons, furtherOf]
    split
    · rename_i hlt
      obtain ⟨l₁, s, l₂, hl, hs, h₁, h₂⟩ := foldl_furtherOf l g
      refine ⟨f :: l₁, s, l₂, by rw [hl]; rfl, hs, fun x hx => ?_, h₂⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · -- The stop kept is `g` or one further.
        have hg : g ∈ l₁ ++ s :: l₂ := by rw [← hl]; simp
        rcases List.mem_append.1 hg with hg | hg
        · exact Nat.lt_trans (h₁ g hg) hlt
        · rcases List.mem_cons.1 hg with rfl | hg
          · exact hlt
          · exact Nat.lt_of_le_of_lt (h₂ g hg) hlt
      · exact h₁ x hx
    · rename_i hge
      obtain ⟨l₁, s, l₂, hl, hs, h₁, h₂⟩ := foldl_furtherOf l f
      rcases l₁ with _ | ⟨f', l₁⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hl
        exact ⟨[], f, g :: l, rfl, hs, by simp, fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact h₂ x hx⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hl
        have hf := h₁ f (by simp)
        refine ⟨f :: g :: l₁, s, l₂, rfl, hs, fun x hx => ?_, h₂⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hf
        · rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact h₁ x (by simp [hx])

/-- The arm of a stop among the stops of all of them: those of the arms before it come before it, and so
do those that the arm has before it. -/
theorem flatMap_split {α β : Type} (f : α → List β) : ∀ (as : List α) {l₁ l₂ : List β} {s : β},
    as.flatMap f = l₁ ++ s :: l₂ → ∃ before a after c d, as = before ++ a :: after ∧ f a = c ++ s :: d ∧
      (∀ x ∈ c, x ∈ l₁) ∧ ∀ b ∈ before, ∀ x ∈ f b, x ∈ l₁
  | [], l₁, l₂, s, h => by simp at h
  | a :: as, l₁, l₂, s, h => by
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨c, rfl, hc⟩ | ⟨c, hc, h'⟩
    · obtain ⟨before, a', after, c', d, rfl, hs, hc', hb⟩ := flatMap_split f as hc
      refine ⟨a :: before, a', after, c', d, rfl, hs, fun x hx => by simp [hc' x hx], fun b hb' x hx => ?_⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      · simp [hx]
      · simp [hb b hb' x hx]
    · rcases c with _ | ⟨s', c⟩
      · rw [List.append_nil] at hc
        subst hc
        obtain ⟨before, a', after, c', d, rfl, hs, hc', hb⟩ := flatMap_split f as (l₁ := []) h'.symm
        refine ⟨a :: before, a', after, c', d, rfl, hs, fun x hx => by simpa using hc' x hx, fun b hb' x hx => ?_⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hx
        · simpa using hb b hb' x hx
      · obtain ⟨rfl, -⟩ := List.cons.inj h'
        exact ⟨[], a, as, l₁, c, rfl, hc, fun _ hx => hx, by simp⟩

/-- **The token of E0222** (macros.matching): a use that no arm of an accepted macro matches is reported
at a token `r` begins with, where an arm `a` expects `w`.

* No arm has a stop further than `r`, and no arm before `a` has one as far: `a` is the first of those
  that reach the furthest token.
* `w` is the first thing that `a` expected there: each stop that it had before is at an earlier token.
  Matching tries another round of a repetition before what follows the repetition (`Matcher.stops`).
* `a` takes every token before `r`, and `w` comes next in it.
* `w` isn't what stands at `r`, so the message is never wrong about what the user wrote.

Missing from macros.matching: the words of the message, and that a macro whose declaration has an
error reports nothing at its uses. -/
theorem furthest {arms : List MacroArm} {u : Use} (hne : arms ≠ []) (hacc : ∀ a ∈ arms, a.accepted = true)
    (hnone : ∀ a ∈ arms, a.run G u = none) :
    ∃ r w before a after pre tried rest, report G arms u = some (r, w) ∧ arms = before ++ a :: after ∧
      a.stops G u = tried ++ (r, w) :: rest ∧ (∀ s ∈ tried, r.length < s.1.length) ∧
      (∀ b ∈ arms, ∀ s ∈ b.stops G u, r.length ≤ s.1.length) ∧
      (∀ b ∈ before, ∀ s ∈ b.stops G u, r.length < s.1.length) ∧
      u.flat = pre ++ r ∧ a.Expects G pre w ∧ ¬w.Stands G r := by
  unfold report
  cases hl : arms.flatMap (·.stops G u) with
  | nil =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.flatMap_eq_nil_iff] at hl
    exact absurd (hl a (by simp)) (MacroArm.stops_of_none (hacc a (by simp)) (hnone a (by simp)))
  | cons f l =>
    obtain ⟨l₁, ⟨r, w⟩, l₂, hs, hf, h₁, h₂⟩ := foldl_furtherOf l f
    obtain ⟨before, a, after, tried, rest, harms, ha, ht, hb⟩ := flatMap_split _ arms (hl.trans hs)
    obtain ⟨pre, hpre, hx, hn⟩ := MacroArm.stops_sound (a := a) (u := u) (s := (r, w)) (by rw [ha]; simp)
    refine ⟨r, w, before, a, after, pre, tried, rest, hf, harms, ha, fun s hs' => h₁ s (ht s hs'), fun b hb' s hsb => ?_,
      fun b hb' s hsb => h₁ s (hb b hb' s hsb), hpre, hx, hn⟩
    have hmem : s ∈ l₁ ++ (r, w) :: l₂ := by
      rw [← hs, ← hl]; exact List.mem_flatMap.2 ⟨b, hb', hsb⟩
    rcases List.mem_append.1 hmem with hmem | hmem
    · exact Nat.le_of_lt (h₁ s hmem)
    · rcases List.mem_cons.1 hmem with rfl | hmem
      · exact Nat.le_refl _
      · exact h₂ s hmem

/-! ## Examples -/

private abbrev x : Tree := .tok (.lower "x")
private abbrev one : Tree := .tok (.atom "1")
private abbrev two : Tree := .tok (.atom "2")
private abbrev three : Tree := .tok (.atom "3")

private def arm (p : List Matcher) : MacroArm := ⟨.paren, p, none, []⟩

/-- `($a: name, 1)` and `($a: name, 2)` both reach the `3` of `(x, 3)`: the message speaks of the
first. -/
example : report small [arm [.frag "a" .name, .tok .comma, .tok (.atom "1")],
      arm [.frag "a" .name, .tok .comma, .tok (.atom "2")]] ⟨.paren, [x, .tok .comma, three], none⟩ =
    some ([.tok (.atom "3"), .closer .paren], .tok (.atom "1")) := by decide +kernel

/-- `([$a: name, $b: name] 1)` takes `x,` of `([x, 2] 3)` and stops at the `2`, and `($a: name)` stops
at the bracket: the first gets further, wherever it stands among the arms. -/
example : let g := arm [.group .bracket [.frag "a" .name, .tok .comma, .frag "b" .name], .tok (.atom "1")]
    let u : Use := ⟨.paren, [.group .bracket [x, .tok .comma, two], three], none⟩
    let r : Stop := ([.tok (.atom "2"), .closer .bracket, .tok (.atom "3"), .closer .paren], .form .name)
    report small [g, arm [.frag "a" .name]] u = some r ∧ report small [arm [.frag "a" .name], g] u = some r := by
  decide +kernel

/-- A round that a repetition leaves counts: `$($a: name, 1);*` on `(x, 2)` is reported at the `2`,
though the repetition leaves `x` too. -/
example : report small [arm [.rep [.frag "a" .name, .tok .comma, .tok (.atom "1")] (some .semi) false]]
      ⟨.paren, [x, .tok .comma, two], none⟩ =
    some ([.tok (.atom "2"), .closer .paren], .tok (.atom "1")) := by decide +kernel

/-- An arm that expects several things at the token is told of the first that it tried. `($($a: name)* 2)`
on `(x 3)` tries another name, then the `2`. `($($a: name $($b: Name)*)*)` on `(x X 3)` tries another
`Upper` name, then another round of the outer repetition, whose name comes first in the pattern. -/
example : report small [arm [.rep [.frag "a" .name] none false, .tok (.atom "2")]] ⟨.paren, [x, three], none⟩ =
      some ([.tok (.atom "3"), .closer .paren], .form .name) ∧
    report small [arm [.rep [.frag "a" .name, .rep [.frag "b" .Name] none false] none false]]
        ⟨.paren, [x, .tok (.upper "X"), three], none⟩ =
      some ([.tok (.atom "3"), .closer .paren], .form .Name) := by decide +kernel

/-- A closing delimiter that comes too soon, a trailing block that is missing, and one too many. -/
example : report small [arm [.frag "a" .name, .tok .comma, .frag "b" .name]] ⟨.paren, [x, .tok .comma], none⟩ =
      some ([.closer .paren], .form .name) ∧
    report small [⟨.paren, [.frag "a" .name], some "b", []⟩] ⟨.paren, [x], none⟩ =
      some ([.closer .paren], .trailing) ∧
    report small [arm [.frag "a" .name]] ⟨.paren, [x], some [one]⟩ =
      some ([.opener .brace, .tok (.atom "1"), .closer .brace], .done) := by decide +kernel

/-- Without the rule that a repetition holds a fragment, an arm could match nothing and expect
nothing: `$()+` has no stop. -/
example : (arm [.rep [] none true]).accepted = false ∧
    ((arm [.rep [] none true]).run small ⟨.paren, [x], none⟩).isNone = true ∧
    (arm [.rep [] none true]).stops small ⟨.paren, [x], none⟩ = [] := by decide +kernel

end Stilt.Staging
