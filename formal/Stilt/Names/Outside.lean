import Stilt.Names.Releases

/-!
# What isn't in an API

Private items and members are no part of a package's API, so a version that adds, changes
or removes one needs only a new patch version (versions.outside-api). This file proves it of
`Package.api`, for a private item added to a module and a private function added to a type,
and that what verification proves changes nothing either. No path or call of another package
stops at what is private (`Stilt.Names.Unseen`, `Stilt.Names.Breaks`).

Bodies, constants' values, doc comments and tests are in no part of the model. What an API is the
same for is `Stilt.Names.Same`.
-/

namespace Stilt.Names

variable {S : Type}

/-- What a module gives the API at a name, when a private item is added to the module. An
item that has the name already stays the one named. -/
theorem private_added {is : List (Item (Decl S))} {i : Item (Decl S)} (hp : i.isPub = false)
    (s : Space) (x : String) :
    (named (is ++ [i]) s x).bind Package.entryOf = (named is s x).bind Package.entryOf := by
  unfold named
  rw [List.find?_append]
  cases is.find? _ with
  | some j => rfl
  | none =>
      simp only [Option.none_or, Option.bind_none, List.find?_singleton]
      split
      · simp [Package.entryOf, hp]
      · rfl

/-- A package with a private item added to one of its modules. -/
def Package.withPrivate (Q : Package S) (n : ModName) (i : Item (Decl S)) : Package S :=
  { Q with modules := Q.modules.addItem n i }

/-- It has the API that it had, so a new patch version is enough (versions.outside-api,
versions.change-needed). -/
theorem private_item_outside [DecidableEq S] [Signature S] {Q : Package S} (hQ : Q.Ok) {n : ModName}
    {i : Item (Decl S)} (hn : ∃ m ∈ Q.modules, m.name = n) (hp : i.isPub = false) :
    Q.api.change (Q.withPrivate n i).api = .patch := by
  refine Api.same_patch (fun a => ?_) rfl fun _ _ => hQ.once
  have hitems : (Q.withPrivate n i).modules.items = withItem Q.modules.items n i :=
    addItem_items Q.modules n i hn
  have same : ∀ m s x, (named ((Q.withPrivate n i).modules.items m) s x).bind
      Package.entryOf = (named (Q.modules.items m) s x).bind Package.entryOf := by
    intro m s x
    rw [hitems]
    unfold withItem
    split
    · exact private_added hp s x
    · rfl
  cases a with
  | module m =>
      have : (Q.withPrivate n i).modules.map (·.name) = Q.modules.map (·.name) := by
        simp only [Package.withPrivate, Modules.addItem, List.map_map]
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply]
        split <;> rfl
      simp only [Package.api, Package.entry, this]
      rfl
  | item m s x => exact same m s x
  | member m t x =>
      have sees : (Q.withPrivate n i).seesType (m, t) = Q.seesType (m, t) := by
        have h := same m .type t
        unfold Package.seesType
        revert h
        cases named ((Q.withPrivate n i).modules.items (m, t).1) .type (m, t).2 <;>
          cases named (Q.modules.items (m, t).1) .type (m, t).2 <;>
          simp [Package.entryOf] <;> grind
      simp only [Package.api, Package.entry, sees]
      rfl
  | impl t ty => rfl

/-- A package with a private function added to a type's inherent impl. -/
def Package.withPrivateMember (Q : Package S) (k : Member S) : Package S :=
  { Q with members := Q.members ++ [k] }

/-- It has the API that it had (versions.outside-api).

Missing from versions.outside-api: bodies, what a macro expands to, constants' values, doc
comments and tests. -/
theorem private_member_outside [DecidableEq S] [Signature S] {Q : Package S} (hQ : Q.Ok)
    {k : Member S} (hp : k.item.isPub = false) :
    Q.api.change (Q.withPrivateMember k).api = .patch := by
  refine Api.same_patch (fun a => ?_) rfl fun _ _ => hQ.once
  cases a with
  | member m t x =>
      have : (named ((Q.withPrivateMember k).membersOf (m, t)) .value x).bind
          Package.entryOf = (named (Q.membersOf (m, t)) .value x).bind Package.entryOf := by
        unfold Package.membersOf Package.withPrivateMember
        rw [List.filter_append, List.map_append]
        by_cases h : k.module = m ∧ k.type = t
        · simpa [h] using private_added hp .value x
        · simp [h]
      simp only [Package.api, Package.entry]
      rw [this]
      rfl
  | _ => rfl

/-- A change of what verification proves needs no new version (versions.facts-without-proofs).
It holds by the definition of `Facts.change`, which reads the facts that a function has when
nothing is proved, and takes them as given.

Missing from versions.facts-without-proofs: where each of these facts comes from. -/
theorem proofs_outside (f g : Facts) (p q : List Fact) :
    ({ f with proved := p } : Facts).change { g with proved := q } = f.change g := rfl

/-- **A version that only moves to another edition needs a new patch version**, and breaks no caller
(versions.edition): the edition is in the manifest, which the API doesn't hold, and no check of
another package's code reads it. -/
theorem edition_outside [DecidableEq S] [Signature S] {Q : Package S} (hQ : Q.Ok) (year : Nat) :
    Q.api.change { Q with edition := year }.api = .patch ∧
      ∀ c : Caller S, c.Checks Q → c.Checks { Q with edition := year } :=
by
  refine ⟨Api.same_patch (fun a => by cases a <;> rfl) rfl fun _ _ => hQ.once, fun c h =>
    ⟨h.paths, h.members, h.bounds, fun u hu => ?_, h.own, fun u hu => ?_, h.imports, h.grants⟩⟩
  · obtain ⟨hc, hn⟩ := h.calls u hu
    refine ⟨?_, hn⟩
    revert hc
    generalize u.callee = r
    intro hc
    cases hc with
    | inherent a b c d e => exact .inherent a b c d e
    | impl a b c d => exact .impl a b c d
    | field a b c => exact .field a b c
  · have q := h.queries u hu
    exact ⟨q.query, q.known, q.inherent, q.impls, q.own⟩

end Stilt.Names
