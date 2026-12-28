import Stilt.Names.Stable

/-!
# Paths past what other modules keep private

A path passes over what another module keeps private, and means what it would mean if that
weren't declared (program.visibility). `walk` reads a path so: where a private item of another
module has the name of a child module, the path goes on into the child, and only a name that
nothing else has is E0213 (program.child-modules). This file proves what the rule is for:

- a path names an item exactly when it names it with every other module's private items taken
  out (`unseen`), so a module may add, change or remove them in any version (`private_change`);
- a program whose module gains a private item keeps the item that every path of the others
  names (`add_private_stable`), with none of the conditions that an item they may name has.
-/

namespace Stilt.Names

variable {α : Type}

theorem seen_seen (me : ModName) (look : ModName → List (Item α)) :
    seen me (seen me look) = seen me look := by
  funext n
  simp [seen, List.filter_filter]

variable {look look' : ModName → List (Item α)} {isNs : ModName → Bool} {me : ModName}
  {s : Space}

/-- Two programs that show `me` the same items give its paths the same items. -/
theorem same_seen (same : seen me look = seen me look') {h : ModName} {i : Item α}
    {r : List String} : ∀ {p : List String} {n : ModName},
      walk look isNs me s n p = .item h i r → walk look' isNs me s n p = .item h i r
  | [], _, e => by simp [walk] at e
  | x :: p, n, e => by
      unfold walk at e ⊢
      rw [← same]
      cases hk : pick (seen me look n) s p x with
      | some j => rw [hk] at e; exact e
      | none =>
          rw [hk] at e
          dsimp only at e ⊢
          split at e
          · next hc => rw [ite_eq_left hc]; exact same_seen same e
          · repeat' split at e
            all_goals cases e

/-- A path names an item exactly when it would if no other module declared anything private
(program.visibility). -/
theorem unseen {h : ModName} {i : Item α} {r : List String} {p : List String} {n : ModName} :
    walk look isNs me s n p = .item h i r ↔ walk (seen me look) isNs me s n p = .item h i r :=
  ⟨same_seen (seen_seen me look).symm, same_seen (seen_seen me look)⟩

/-- So a path is E0213 only where it names no item once what is private is taken out
(program.visibility). -/
theorem hidden_names_nothing {p : List String} {n : ModName}
    (hidden : walk look isNs me s n p = .hidden) {h : ModName} {i : Item α} {r : List String} :
    walk (seen me look) isNs me s n p ≠ .item h i r := fun e => by
  rw [unseen.mpr e] at hidden
  cases hidden

/-- A module that adds a private item takes no path from another module, and gives it none,
whatever the item's name: neither a child module's nor a constant's hides anything
(program.child-modules, versions.outside-api). The same holds of one that it removes. -/
theorem private_change {a : ModName} {i : Item α} (hi : i.isPub = false) (ha : a ≠ me)
    {h : ModName} {j : Item α} {r : List String} {p : List String} {n : ModName} :
    walk (withItem look a i) isNs me s n p = .item h j r ↔
      walk look isNs me s n p = .item h j r :=
  ⟨same_seen (add_private_unseen hi ha), same_seen (add_private_unseen hi ha).symm⟩

/-! ## Whole programs -/

/-- A program whose module `a` declares one more private item has the same item for every path
of its other modules, under no condition on the item's name: what a package keeps private is no
part of what its dependents check against (versions.outside-api, program.visibility). -/
theorem add_private_stable {P : Modules α} {m : Module α} {a : ModName} {i : Item α}
    (ha : ∃ m' ∈ P, m'.name = a) (hp : a ≠ prelude) (hm : a ≠ m.name) (hi : i.isPub = false)
    {locals : List String} {s : Space} {p : List String} {h : ModName} {j : Item α}
    {r : List String} :
    resolve (P.addItem a i) m locals s p = .item h j r ↔
      resolve P m locals s p = .item h j r := by
  have hpre : (P.addItem a i).items prelude = P.items prelude := by
    rw [addItem_items P a i ha]; simp [withItem, Ne.symm hp]
  have htop : ∀ s x, top (P.addItem a i) m locals s x = top P m locals s x := by
    intro s x; simp only [top, hpre]
  cases p with
  | nil => exact Iff.rfl
  | cons x rest =>
      have hfirst : first (P.addItem a i) m locals s rest x = first P m locals s rest x := by
        simp only [first, htop]
      simp only [resolve]
      rw [hfirst, addItem_items P a i ha, addItem_isNamespace]
      cases first P m locals s rest x with
      | none => exact Iff.rfl
      | some t => cases t with
        | «local» => exact Iff.rfl
        | item home k => exact Iff.rfl
        | module n => exact private_change hi hm

/-! ## Examples -/

/-- A module `a` with a private function `b` and a private type `T`, and its child `a.b`. -/
def screened : ModName → List (Item Unit) := fun n =>
  if n = ["a"] then
    [⟨"b", .fn, false, ()⟩, ⟨"T", .type, false, ()⟩, ⟨"P", .type, true, ()⟩]
  else if n = ["a", "b"] then [⟨"c", .fn, true, ()⟩] else []

def screenedNs : ModName → Bool := fun n => n = ["a"] ∨ n = ["a", "b"]

/-- `a.b.c` goes on past the private `b`; `a.b.d` is unknown in `a.b`;
`a.b` alone and `a.T.new` are E0213; a type is no value, private or not; and in `a` itself, its
own `b` hides the child. -/
example :
    let from_ (me : ModName) := walk screened screenedNs me .value ["a"]
    from_ ["main"] ["b", "c"] = .item ["a", "b"] ⟨"c", .fn, true, ()⟩ [] ∧
      from_ ["main"] ["b", "d"] = .unknown ∧ from_ ["main"] ["b"] = .hidden ∧
      from_ ["main"] ["T", "new"] = .hidden ∧ from_ ["main"] ["T"] = .wrongKind ∧
      from_ ["main"] ["P"] = .wrongKind ∧ from_ ["a"] ["b", "c"] = .wrongKind := by decide

end Stilt.Names
