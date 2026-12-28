import Stilt.Names.Stable

/-!
# What `use` binds, and what must be qualified

A `use` binds a module, or a namespace that holds modules, and never an item. One whose path
names an item is E0230, and one whose path names nothing is E0205
(program.what-use-binds, program.namespaces). `useError` tells the two apart, and
`use_of_item` and `use_of_nothing` prove that it does so as a path in code is read: E0230 is
at a path that the module of an item could name it by, and E0205 at one that names nothing at
all, from anywhere.

So a bare name in code is an item of its own module or of the prelude (`qualified`), and
every other name is written through a module. And no local takes the name of an import
(`import_not_captured`).
-/

namespace Stilt.Names

variable {α : Type}

/-- Whether a path from the namespace `n` comes to an item, whatever the item's namespace
and visibility, and whatever follows it. -/
def Modules.reaches (P : Modules α) : ModName → List String → Bool
  | _, [] => false
  | n, x :: rest =>
      (P.items n).any (·.name == x) ||
        (P.isNamespace (n ++ [x]) && P.reaches (n ++ [x]) rest)

/-- The error of a `use`. -/
inductive UseError where
  /-- E0205: its path names neither a namespace nor an item. -/
  | unknownModule
  /-- E0230: its path names an item. -/
  | item
  deriving DecidableEq, Repr

/-- The error of a `use` of the path `u`, none when `u` is a namespace. -/
def useError (P : Modules α) (u : ModName) : Option UseError :=
  if P.isNamespace u then none
  else if P.reaches [] u then some .item
  else some .unknownModule

/-- A prefix of a namespace is one. -/
theorem isNamespace_prefix {P : Modules α} {n p : ModName}
    (h : P.isNamespace (n ++ p) = true) : P.isNamespace n = true := by
  simp only [Modules.isNamespace, List.any_eq_true, List.isPrefixOf_iff_prefix] at h ⊢
  obtain ⟨m, hm, hp⟩ := h
  exact ⟨m, hm, (List.prefix_append n p).trans hp⟩

theorem ofItem_not {me home : ModName} {i : Item α} {rest : List String} :
    ofItem me home i rest ≠ .unknown ∧ ∀ k, ofItem me home i rest ≠ .ns k := by
  unfold ofItem
  split
  · simp
  · split <;> simp

/-- A path that is no namespace names none. -/
theorem walk_no_namespace {P : Modules α} {me : ModName} {s : Space} {k : ModName} :
    ∀ {p : List String} {n : ModName}, P.isNamespace (n ++ p) = false → p ≠ [] →
      walk P.items P.isNamespace me s n p ≠ .ns k
  | [], _, _, h => absurd rfl h
  | x :: rest, n, hn, _ => by
      unfold walk
      split
      · exact ofItem_not.2 k
      · split
        · next hr => exact walk_no_namespace (by simpa using hn) hr.1
        · next hr =>
            split
            · simp
            · split
              · simp
              · split
                · next hx =>
                    have : rest = [] := Decidable.byContradiction fun he => hr ⟨he, hx⟩
                    subst this
                    rw [hn] at hx; cases hx
                · simp

/-- A path that comes to an item names it, or is an error about it, in either namespace, for
the module that declares the item. -/
theorem walk_reaches {P : Modules α} : ∀ {p : List String} {n : ModName},
    P.reaches n p = true → ∃ home, ∀ s, walk P.items P.isNamespace home s n p ≠ .unknown
  | [], _, h => by simp [Modules.reaches] at h
  | x :: rest, n, h => by
      cases ha : (P.items n).any (·.name == x) with
      | true =>
          refine ⟨n, fun s => ?_⟩
          have all : seen n P.items n = P.items n := by simp [seen]
          unfold walk
          rw [all]
          split
          · exact ofItem_not.1
          · next hk =>
              split
              · next hr =>
                  obtain ⟨i, hi, hx⟩ := List.any_eq_true.mp ha
                  exact absurd (by simpa using hx) ((pick_none hr.1).mp hk i hi)
              · split
                · simp
                · simp
      | false =>
          simp only [Modules.reaches, ha, Bool.false_or, Bool.and_eq_true] at h
          have hr : rest ≠ [] := by rintro rfl; simp [Modules.reaches] at h
          obtain ⟨home, hw⟩ := walk_reaches h.2
          refine ⟨home, fun s => ?_⟩
          have : pick (seen home P.items n) s rest x = none :=
            (pick_none hr).mpr fun i hi e =>
              List.any_eq_false.mp ha i (List.mem_filter.mp hi).1 (by simp [e])
          unfold walk
          rw [this]
          dsimp only
          rw [ite_eq_left ⟨hr, h.1⟩]
          exact hw s

/-- A path that comes to no item and isn't a namespace names nothing. -/
theorem walk_unknown {P : Modules α} {me : ModName} {s : Space} :
    ∀ {p : List String} {n : ModName}, p ≠ [] → P.reaches n p = false →
      P.isNamespace (n ++ p) = false → walk P.items P.isNamespace me s n p = .unknown
  | [], _, hp, _, _ => absurd rfl hp
  | x :: rest, n, _, h, hn => by
      simp only [Modules.reaches, Bool.or_eq_false_iff] at h
      unfold walk
      have none : ∀ is : List (Item α), (∀ i ∈ is, i ∈ P.items n) →
          pick is s rest x = none := by
        intro is sub
        cases hk : pick is s rest x with
        | none => rfl
        | some i =>
            have := List.any_eq_false.mp h.1 i (sub i (pick_mem hk).1)
            simp [(pick_mem hk).2] at this
      rw [none (seen me P.items n) fun i hi => (List.mem_filter.mp hi).1,
        none (P.items n) fun _ hi => hi]
      by_cases hx : P.isNamespace (n ++ [x]) = true
      · cases rest with
        | nil => rw [hn] at hx; cases hx
        | cons y rest =>
            dsimp only
            rw [ite_eq_left ⟨by simp, hx⟩]
            exact walk_unknown (by simp) (by simpa [hx] using h.2) (by simpa using hn)
      · simp [hx, h.1]

/-- A `use` is E0230 where a path in code would come to an item, whatever its visibility:
from no module does the path name a namespace, and the item's own module finds something by
it. Another module may find nothing, where the path goes on past a private item
(program.what-use-binds, program.visibility).

Missing from program.what-use-binds: the message and the fix of E0230. -/
theorem use_of_item {P : Modules α} {u : ModName} (h : useError P u = some .item) :
    (∀ me s k, walk P.items P.isNamespace me s [] u ≠ .ns k) ∧
      ∃ home, ∀ s, walk P.items P.isNamespace home s [] u ≠ .unknown := by
  unfold useError at h
  split at h
  · cases h
  · next hn =>
      split at h
      · next hr =>
          have hu : u ≠ [] := by rintro rfl; simp [Modules.reaches] at hr
          exact ⟨fun _ _ _ => walk_no_namespace (by simpa using hn) hu, walk_reaches hr⟩
      · cases h

/-- A `use` is E0205 where its path names nothing, neither a namespace nor an item
(program.namespaces).

Missing from program.namespaces: that the name bound by a `use` with an error has the error
type. -/
theorem use_of_nothing {P : Modules α} {u : ModName} (hu : u ≠ [])
    (h : useError P u = some .unknownModule) (me : ModName) (s : Space) :
    walk P.items P.isNamespace me s [] u = .unknown := by
  unfold useError at h
  split at h
  · cases h
  · next hn =>
      split at h
      · cases h
      · next hr => exact walk_unknown hu (by simpa using hr) (by simpa using hn)

/-- The check `Module.Ok.known` is that no `use` has either error. -/
theorem known_iff {P : Modules α} {m : Module α} (hu : ∀ u ∈ m.uses, u ≠ []) :
    (∀ u ∈ m.uses, u ≠ [] ∧ P.isNamespace u = true) ↔ ∀ u ∈ m.uses, useError P u = none := by
  refine ⟨fun h u hm => by simp [useError, (h u hm).2], fun h u hm => ⟨hu u hm, ?_⟩⟩
  have := h u hm
  unfold useError at this
  split at this
  · assumption
  · split at this <;> cases this

/-- A bare name is an item of its own module or of the prelude: an item of any other module
is written through a module that `use` binds (program.qualified-names).

Missing from program.qualified-names: patterns, which name a variant through the type that
they match. -/
theorem qualified {P : Modules α} {m : Module α} {locals : List String} {s : Space}
    {x : String} {home : ModName} {i : Item α} {rest : List String}
    (h : resolve P m locals s [x] = .item home i rest) : home = m.name ∨ home = prelude := by
  simp only [resolve] at h
  split at h
  · simp at h
  · next h' j hf =>
      obtain ⟨rfl, rfl, rfl⟩ := ofItem_item h
      have hb := (binds_of_top (by simpa [first] using hf)).resolve_left (by simp)
      cases hb with
      | own _ _ _ => exact .inl rfl
      | prelude _ _ _ => exact .inr rfl
  · next n hf => simp [walk] at h
  · simp at h

/-! ## Locals and imports -/

/-- A local named after an imported module is E0207 (program.one-value-namespace). -/
def LocalsOk (m : Module α) (locals : List String) : Prop :=
  ∀ x ∈ locals, ∀ u ∈ m.uses, u.getLast? ≠ some x

/-- An import means its module at every place of every body: with no local named after it,
`m.f` is what the namespace `m` holds under `f`, whatever locals are in scope
(program.one-value-namespace). The type namespace, which `m` is read in first, holds no
`m`: a type's name is an uppercase identifier, and a module's a lowercase one. -/
theorem import_not_captured {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P)
    {locals : List String} (hl : LocalsOk m locals) {n : ModName} (hn : n ∈ m.uses)
    {x : String} (hx : n.getLast? = some x) (hcase : ∀ t, ¬Binds P m .type x t)
    {s : Space} {y : String} {rest : List String} :
    resolve P m locals s (x :: y :: rest)
      = walk P.items P.isNamespace m.name s n (y :: rest) := by
  have ht : top P m locals .type x = none := by
    cases h : top P m locals .type x with
    | none => rfl
    | some t => exact absurd ((top_iff hP hm (by simp)).mp h) (hcase t)
  have hv : top P m locals .value x = some (.module n) :=
    (top_iff hP hm (fun _ h => hl x h n hn hx)).mpr (.use hn hx rfl)
  simp [resolve, first, ht, hv]

/-! ## Examples -/

/-- `std.sync` declares the type `Shared`, and `std.io` a private function. -/
def library : Modules Unit :=
  [⟨["std", "sync"], [⟨"Shared", .type, true, ()⟩], []⟩,
   ⟨["std", "io"], [⟨"raw", .fn, false, ()⟩], []⟩]

/-- The paragraphs' examples: `use std` and `use std.io` bind namespaces, naming `Shared`,
a member of it or a private item is E0230, and `std.Io` and `nothing` name nothing. -/
example :
    [["std"], ["std", "io"]].map (useError library) = [none, none] ∧
      [["std", "sync", "Shared"], ["std", "sync", "Shared", "new"], ["std", "io", "raw"]].map
        (useError library) = [some .item, some .item, some .item] ∧
      [["std", "Io"], ["std", "io", "nothing"], ["nothing"]].map (useError library) =
        [some .unknownModule, some .unknownModule, some .unknownModule] := by decide

end Stilt.Names
