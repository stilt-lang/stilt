import Stilt.Names.Stable

/-!
# Paths past what other modules keep private

A path passes over what another module keeps private, and means what it would mean if that
weren't declared (program.visibility). `past` reads a path so: where a private item of another
module has the name of a child module, the path goes on into the child, and only a name that
nothing else has is E0213 (program.child-modules). This file proves what the rule is for:

- a path names an item exactly when it names it with every other module's private items taken
  out (`unseen`), so a module may add, change or remove them in any version (`private_change`);
- a program whose module gains a private item keeps the meaning of every path of the others
  (`add_private_stable`);
- every path that names an item where a private one stops it, as `walk` reads paths, names the
  same item here (`extends_walk`), so the rule changes no program that checked;
- the path is still the item's address (`past_address`).

`walk`, of `Stilt.Names.Scope`, stops at a private item, and `hidden_child_changes` shows what
that costs: a private function breaks another package.
-/

namespace Stilt.Names

variable {α : Type}

/-- What a path names from the namespace `n`, written in the module `me`: it looks at the items
that `me` may name, then at the child module where more names follow, and at what is private
last (program.visibility, program.child-modules). -/
def past (look : ModName → List (Item α)) (isNs : ModName → Bool) (me : ModName)
    (s : Space) : ModName → List String → Meaning α
  | n, [] => .ns n
  | n, x :: rest =>
      match pick (seen me look n) s rest x with
      | some i => ofItem me n i rest
      | none =>
          if rest ≠ [] ∧ isNs (n ++ [x]) = true then past look isNs me s (n ++ [x]) rest
          else if (pick (look n) s rest x).isSome then .hidden
          else if (look n).any (·.name == x) then .wrongKind
          else if isNs (n ++ [x]) then .ns (n ++ [x])
          else .unknown

theorem seen_seen (me : ModName) (look : ModName → List (Item α)) :
    seen me (seen me look) = seen me look := by
  funext n
  simp [seen, List.filter_filter]

variable {look look' : ModName → List (Item α)} {isNs : ModName → Bool} {me : ModName}
  {s : Space}

/-- Two programs that show `me` the same items give its paths the same items. -/
theorem same_seen (same : seen me look = seen me look') {h : ModName} {i : Item α}
    {r : List String} : ∀ {p : List String} {n : ModName},
      past look isNs me s n p = .item h i r → past look' isNs me s n p = .item h i r
  | [], _, e => by simp [past] at e
  | x :: p, n, e => by
      unfold past at e ⊢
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
    past look isNs me s n p = .item h i r ↔ past (seen me look) isNs me s n p = .item h i r :=
  ⟨same_seen (seen_seen me look).symm, same_seen (seen_seen me look)⟩

/-- A module that adds a private item takes no path from another module, and gives it none,
whatever the item's name: neither a child module's nor a constant's hides anything
(program.child-modules, versions.outside-api). The same holds of one that it removes. -/
theorem private_change {a : ModName} {i : Item α} (hi : i.isPub = false) (ha : a ≠ me)
    {h : ModName} {j : Item α} {r : List String} {p : List String} {n : ModName} :
    past (withItem look a i) isNs me s n p = .item h j r ↔
      past look isNs me s n p = .item h j r :=
  ⟨same_seen (add_private_unseen hi ha), same_seen (add_private_unseen hi ha).symm⟩

theorem named_seen {is : List (Item α)} {q : Item α → Bool} {x : String} {i : Item α}
    (h : named is s x = some i) (hq : q i = true) : named (is.filter q) s x = some i := by
  unfold named at *
  induction is with
  | nil => cases h
  | cons a is ih =>
      cases ha : (a.name == x && a.space == s) with
      | true =>
          simp only [List.find?_cons, ha] at h
          cases h
          rw [List.filter_cons_of_pos hq]
          simp only [List.find?_cons, ha]
      | false =>
          simp only [List.find?_cons, ha] at h
          rw [List.filter_cons]
          split
          · simp only [List.find?_cons, ha]; exact ih h
          · exact ih h

theorem named_none {is : List (Item α)} {q : Item α → Bool} {x : String}
    (h : named is s x = none) : named (is.filter q) s x = none :=
  List.find?_eq_none.mpr fun i hi => List.find?_eq_none.mp h i (List.mem_filter.mp hi).1

/-- What a name picks, it picks among the items that are seen when it is one of them. -/
theorem pick_seen {is : List (Item α)} {q : Item α → Bool} {rest : List String} {x : String} :
    (∀ {i}, pick is s rest x = some i → q i = true → pick (is.filter q) s rest x = some i) ∧
      (pick is s rest x = none → pick (is.filter q) s rest x = none) := by
  unfold pick
  constructor
  · intro i h hq
    split at h
    · next hr => rw [ite_eq_left hr]; exact named_seen h hq
    · next hr =>
        rw [ite_eq_right hr]
        rcases Option.or_eq_some_iff.mp h with h | ⟨h0, h⟩
        · rw [named_seen h hq]; rfl
        · rw [named_none h0, Option.none_or]; exact named_seen h hq
  · intro h
    split at h
    · next hr => rw [ite_eq_left hr]; exact named_none h
    · next hr =>
        obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.mp h
        rw [ite_eq_right hr, named_none h1, named_none h2]; rfl

/-- Every path that names an item when a private one stops it names the same when it doesn't:
passing over private items gives paths that were errors a meaning, and changes none. -/
theorem extends_walk {h : ModName} {i : Item α} {r : List String} :
    ∀ {p : List String} {n : ModName}, walk look isNs me s n p = .item h i r →
      past look isNs me s n p = .item h i r
  | [], _, e => by simp [walk] at e
  | x :: p, n, e => by
      unfold walk at e
      unfold past
      split at e
      · next j hj =>
          have vis : (j.isPub || n == me) = true := by
            cases hp : j.isPub with
            | true => simp
            | false =>
                by_cases hne : n = me
                · simp [hne]
                · simp [ofItem, hne, hp] at e
          have := (pick_seen (s := s) (q := fun i => i.isPub || n == me)).1 hj vis
          simp only [seen, this]
          exact e
      · next hj =>
          have := (pick_seen (s := s) (q := fun i => i.isPub || n == me)).2 hj
          simp only [seen, this]
          split at e
          · cases e
          · split at e
            · next hns =>
                have hp : p ≠ [] := by
                  rintro rfl
                  simp [walk] at e
                rw [ite_eq_left ⟨hp, hns⟩]
                exact extends_walk e
            · cases e

/-- The path that names an item is still its address, and the item is one that `me` may name
(program.what-use-binds, program.visibility). -/
theorem past_address {h : ModName} {i : Item α} {r : List String} :
    ∀ {p : List String} {n : ModName}, past look isNs me s n p = .item h i r →
      n ++ p = h ++ i.name :: r ∧ i ∈ look h ∧ (h ≠ me → i.isPub = true)
  | [], _, e => by simp [past] at e
  | x :: p, n, e => by
      unfold past at e
      split at e
      · next j hj =>
          obtain ⟨rfl, rfl, rfl⟩ := ofItem_item e
          obtain ⟨hm, hx⟩ := pick_mem hj
          simp only [seen, List.mem_filter, Bool.or_eq_true, beq_iff_eq] at hm
          exact ⟨by rw [hx], hm.1, fun hne => hm.2.resolve_right hne⟩
      · split at e
        · simpa using past_address e
        · repeat' split at e
          all_goals cases e

/-! ## Whole programs -/

/-- What a path of the module `m` names, as `resolve` has it, with `past` from a module on. -/
def resolvePast (P : Modules α) (m : Module α) (locals : List String) (s : Space) :
    List String → Meaning α
  | [] => .unknown
  | x :: rest => match first P m locals s rest x with
      | some .local => .local rest
      | some (.item home i) => ofItem m.name home i rest
      | some (.module n) => past P.items P.isNamespace m.name s n rest
      | none => .unknown

/-- A program whose module `a` declares one more private item has the same item for every path
of its other modules, under no condition on the item's name: what a package keeps private is no
part of what its dependents check against (versions.outside-api, program.visibility). `walk`
needs the two conditions of `add_item_stable` here. -/
theorem add_private_stable {P : Modules α} {m : Module α} {a : ModName} {i : Item α}
    (ha : ∃ m' ∈ P, m'.name = a) (hp : a ≠ prelude) (hm : a ≠ m.name) (hi : i.isPub = false)
    {locals : List String} {s : Space} {p : List String} {h : ModName} {j : Item α}
    {r : List String} :
    resolvePast (P.addItem a i) m locals s p = .item h j r ↔
      resolvePast P m locals s p = .item h j r := by
  have hpre : (P.addItem a i).items prelude = P.items prelude := by
    rw [addItem_items P a i ha]; simp [withItem, Ne.symm hp]
  have htop : ∀ s x, top (P.addItem a i) m locals s x = top P m locals s x := by
    intro s x; simp only [top, hpre]
  cases p with
  | nil => exact Iff.rfl
  | cons x rest =>
      have hfirst : first (P.addItem a i) m locals s rest x = first P m locals s rest x := by
        simp only [first, htop]
      simp only [resolvePast]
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

/-- `a.b.c` goes on past the private `b`, where `walk` stops at it; `a.b.d` is unknown in `a.b`;
`a.b` alone and `a.T.new` are E0213; a type is no value, private or not; and in `a` itself, its
own `b` hides the child. -/
example :
    let from_ (me : ModName) := past screened screenedNs me .value ["a"]
    from_ ["main"] ["b", "c"] = .item ["a", "b"] ⟨"c", .fn, true, ()⟩ [] ∧
      walk screened screenedNs ["main"] .value ["a"] ["b", "c"] = .hidden ∧
      from_ ["main"] ["b", "d"] = .unknown ∧ from_ ["main"] ["b"] = .hidden ∧
      from_ ["main"] ["T", "new"] = .hidden ∧ from_ ["main"] ["T"] = .wrongKind ∧
      from_ ["main"] ["P"] = .wrongKind ∧ from_ ["a"] ["b", "c"] = .wrongKind := by decide

end Stilt.Names
