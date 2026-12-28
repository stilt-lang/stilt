import Stilt.Names.Callers

/-!
# A compatible version breaks no caller

versions.change-needed rests on one test: a version that needs no new major version breaks
no code that checked against the version before it. The Reference gives the exceptions
(versions.minor-changes-that-break). `compatible` proves the test, for the callers of
`Stilt.Names.Callers`, under conditions that say what the exceptions are:

- `HidesNothing`: no added `pub` item hides a child module (program.child-modules);
- `Unmoved`: the type of a receiver gains no `pub` function of the called method's name, and no
  impl of a trait in scope that gives one (traits.method-resolution);
- no type for which the caller implements a trait gains a `pub` function of the method's name
  (traits.name-clashes), and none that it asks for its shape or its name gains one of the query's
  name (meta.shape-and-name);
- `ProofsKept`: a proof that a limit relied on is still there (versions.lost-proofs).

Under them each path names the item that it did and each call runs what it did.
`Stilt.Names.Breaks` shows that each condition is needed, with a version that needs no new
major version and breaks a caller without it. `Stilt.Names.Meanings` proves that without them a
caller may fail to check, and that nothing in it takes another meaning.
-/

namespace Stilt.Names

variable {S : Type} [DecidableEq S] [Signature S]

/-! ## What an item still gives -/

/-- Every proof that the facts `f` had, `g` has, for a fact that `g` still has. -/
def Facts.ProofsKept (f g : Facts) : Prop := ∀ x ∈ f.proved, x ∈ g.has → x ∈ g.proved

/-- Facts that gain none stay within limits, where the proofs that they rely on stay. -/
theorem Facts.within_keeps {f g : Facts} (h : f.change g ≠ .major) (hp : f.ProofsKept g)
    {w : List Fact} {v : Bool} (hw : f.within w v) : g.within w v :=
  ⟨fun x hx hg => hp x (hw.1 x hx ((Facts.keeps_iff.mp h).1 x hg)) hg,
    fun hv x hx hg => hw.2 hv x hx ((Facts.keeps_iff.mp h).2 x hg)⟩

/-- The same for an item: the proofs of a function, and of each default body of a trait. -/
def Decl.ProofsKept : Decl S → Decl S → Prop
  | .fn _ f, .fn _ g => f.ProofsKept g
  | .trait _ ms, .trait _ ns => ∀ m ∈ ms, ∀ n ∈ ns, m.name = n.name →
      ∀ f g, m.default = some f → n.default = some g → f.ProofsKept g
  | _, _ => True

omit [Signature S] in
/-- An item whose change needs no new major version still gives what code needed of it:
its signature, its freedom from the limited facts, and for a trait the methods that an impl
must give and may leave out (versions.change-needed). -/
theorem Decl.meets_keeps {d e : Decl S} (h : d.change e ≠ .major) (hp : d.ProofsKept e)
    (hu : ∀ p ns, e = .trait p ns → ns.Pairwise fun a b => ¬(a.name = b.name))
    {n : Need S} (hn : d.meets n) : e.meets n := by
  rcases Decl.keeps_iff.mp h with ⟨s, f, g, rfl, rfl, hc⟩ | ⟨p, ms, ns, rfl, rfl, hc⟩ |
    ⟨s, rfl, rfl⟩
  · cases n with
    | fn t w v => exact ⟨hn.1, Facts.within_keeps hc hp hn.2⟩
    | _ => exact absurd hn (by simp [Decl.meets])
  · obtain ⟨hold, hnew⟩ := methodsKeep_iff.mp hc
    have one : ∀ {a b : Method S}, a ∈ ns → b ∈ ns → a.name = b.name → a = b :=
      fun ha hb he => eq_of_pairwise (R := fun a b : Method S => a.name = b.name)
        (fun _ _ e => e.symm) (hu p ns rfl) ha hb he
    -- Each method of the new trait is one of the old, with no new major change.
    have back : ∀ b ∈ ns, ∃ m ∈ ms, m.name = b.name ∧ m.change b ≠ .major := by
      intro b hb
      obtain ⟨m, hm, he⟩ := hnew b hb
      obtain ⟨b', hf, hk⟩ := hold m hm
      have hb' : b'.name = m.name := by simpa using List.find?_some hf
      exact ⟨m, hm, he, one (List.mem_of_find?_eq_some hf) hb (hb'.trans he) ▸ hk⟩
    have forth : ∀ m ∈ ms, ∃ b ∈ ns, b.name = m.name ∧ m.sig = b.sig := by
      intro m hm
      obtain ⟨b, hf, hk⟩ := hold m hm
      exact ⟨b, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf,
        (Method.keeps_iff.mp hk).1⟩
    cases n with
    | impl q written w v =>
        obtain ⟨hq, h1, h2, h3⟩ := hn
        refine ⟨hq, fun b hb hd => ?_, fun g hg => ?_, fun b hb hno g hd => ?_⟩
        · obtain ⟨m, hm, he, hk⟩ := back b hb
          rw [← he]
          refine h1 m hm ?_
          cases hmd : m.default with
          | none => rfl
          | some f =>
              obtain ⟨g, hg, _⟩ := (Method.keeps_iff.mp hk).2 f hmd
              simp [hd] at hg
        · obtain ⟨m, hm, he, hs⟩ := h2 g hg
          obtain ⟨b, hb, hbe, hbs⟩ := forth m hm
          exact ⟨b, hb, hbe.trans he, hbs ▸ hs⟩
        · obtain ⟨m, hm, he, hk⟩ := back b hb
          cases hmd : m.default with
          | none =>
              obtain ⟨g', hg', hge⟩ := h1 m hm hmd
              exact absurd (hge.trans he) (hno g' hg')
          | some f =>
              obtain ⟨g', hg', hfg⟩ := (Method.keeps_iff.mp hk).2 f hmd
              rw [hd, Option.some.injEq] at hg'
              subst hg'
              exact Facts.within_keeps hfg (hp m hm b hb he f g hmd hd)
                (h3 m hm (fun g hg => he ▸ hno g hg) f hmd)
    | method x t =>
        obtain ⟨m, hm, he, hs⟩ := hn
        obtain ⟨b, hb, hbe, hbs⟩ := forth m hm
        exact ⟨b, hb, hbe.trans he, hbs ▸ hs⟩
    | _ => exact absurd hn (by simp [Decl.meets])
  · cases n with
    | shape t => exact hn
    | _ => exact absurd hn (by simp [Decl.meets])

/-! ## Paths -/

/-- What a version adds hides no child module: of the items that other packages may name, none that
is new under its name hides a namespace that was there. Private items hide none
(program.visibility), so they have no condition. -/
def HidesNothing (A B : Package S) : Prop :=
  ∀ n, ∀ i ∈ seen outside B.modules.items n,
    (∀ j ∈ seen outside A.modules.items n, j.name ≠ i.name) →
    A.modules.isNamespace (n ++ [i.name]) = false

/-- The proofs of a version's items are kept, wherever both versions have the item. -/
def ProofsKept (A B : Package S) : Prop :=
  ∀ n s x i j, named (A.modules.items n) s x = some i →
    named (B.modules.items n) s x = some j → i.decl.ProofsKept j.decl

/-- A `pub` item of a version is a `pub` item of the next one, of the same kind, with a
change that needs no new major version. -/
theorem item_kept {A B : Package S} (h : A.api.change B.api ≠ .major) {n : ModName}
    {s : Space} {x : String} {i : Item (Decl S)}
    (hi : named (A.modules.items n) s x = some i) (hp : i.isPub = true) :
    ∃ j, named (B.modules.items n) s x = some j ∧ j.isPub = true ∧ j.kind = i.kind ∧
      i.decl.change j.decl ≠ .major := by
  have he : A.api.entry (.item n s x) = some (.item i.kind i.decl) := by
    simp [Package.api, Package.entry, hi, Package.entryOf, hp]
  obtain ⟨e', he', hc⟩ := (Api.keeps_iff.mp h).1 _ _ he
  obtain ⟨j, hj, hje⟩ := Option.bind_eq_some_iff.mp
    (show (named (B.modules.items n) s x).bind Package.entryOf = some e' from he')
  unfold Package.entryOf at hje
  split at hje
  · next hjp =>
      simp only [Option.some.injEq] at hje
      subst hje
      rw [ne_eq, Entry.change, Change.max_eq_major, not_or, breaks_major] at hc
      exact ⟨j, hj, hjp, by simpa using Eq.symm (by simpa using hc.1), hc.2⟩
  · simp at hje

/-- A namespace of a version is one of the next: no module is removed. -/
theorem namespace_kept {A B : Package S} (h : A.api.change B.api ≠ .major) {n : ModName}
    (hn : A.modules.isNamespace n = true) : B.modules.isNamespace n = true := by
  obtain ⟨m, hm, hp⟩ := List.any_eq_true.mp hn
  have he : A.api.entry (.module m.name) = some (.module (A.tier m.name)) := by
    simp only [Package.api, Package.entry]
    rw [ite_eq_left (List.mem_map.mpr ⟨m, hm, rfl⟩)]
  obtain ⟨e', he', _⟩ := (Api.keeps_iff.mp h).1 _ _ he
  simp only [Package.api, Package.entry] at he'
  split at he'
  · next hb =>
      obtain ⟨k, hk, hke⟩ := List.mem_map.mp hb
      exact List.any_eq_true.mpr ⟨k, hk, hke ▸ hp⟩
  · simp at he'

omit [DecidableEq S] [Signature S] in
/-- The item of a name among those that are seen is the one that the module declares. -/
theorem seen_named {is : List (Item (Decl S))} {q : Item (Decl S) → Bool} {s : Space}
    {x : String} {i : Item (Decl S)}
    (one : is.Pairwise fun i j => ¬(i.name = j.name ∧ i.space = j.space))
    (h : named (is.filter q) s x = some i) : named is s x = some i := by
  obtain ⟨hi, hx, hs⟩ := named_mem h
  have hi := (List.mem_filter.mp hi).1
  cases hn : named is s x with
  | none => exact absurd (List.find?_eq_none.mp hn i hi) (by simp [hx, hs])
  | some j =>
      obtain ⟨hj, hx', hs'⟩ := named_mem hn
      exact congrArg some (eq_of_pairwise
        (R := fun a b : Item (Decl S) => a.name = b.name ∧ a.space = b.space)
        (fun _ _ e => ⟨e.1.symm, e.2.symm⟩) one hj hi ⟨hx'.trans hx.symm, hs'.trans hs.symm⟩)

omit [DecidableEq S] in
/-- What other packages see of a version is `pub`: no module has the name of the one that they look
from. -/
theorem seen_pub {A : Package S} (hA : A.Ok) {n : ModName} {i : Item (Decl S)}
    (hi : i ∈ seen outside A.modules.items n) : i.isPub = true := by
  obtain ⟨hi, hp⟩ := List.mem_filter.mp hi
  obtain ⟨m, hm, rfl, _⟩ := Package.mem_items hi
  simpa [outside, (hA.segments m hm).1] using hp

/-- What a path of another package picks in a module of a version, when a member may follow it, it
picks in the next: the item of the same name, in the same namespace. A type, a trait or an effect
that took a constant's or a variant's place would need a new major version
(versions.change-needed). -/
theorem pick_kept {A B : Package S} (hA : A.Ok) (hB' : B.Ok)
    (h : A.api.change B.api ≠ .major) {n : ModName} {s : Space} {rest : List String} {x : String}
    {i : Item (Decl S)} (hi : pick (seen outside A.modules.items n) s rest x = some i)
    (hp : i.isPub = true) (hm : rest ≠ [] → i.kind.hasMembers = true) :
    ∃ s' j, named (A.modules.items n) s' x = some i ∧
      named (B.modules.items n) s' x = some j ∧
      pick (seen outside B.modules.items n) s rest x = some j ∧ j.isPub = true ∧
      j.kind = i.kind ∧ i.decl.change j.decl ≠ .major := by
  unfold pick at hi ⊢
  split at hi
  · next hr =>
      have hi := seen_named (hA.names n) hi
      obtain ⟨j, hj, hrest⟩ := item_kept h hi hp
      exact ⟨s, j, hi, hj, by
        rw [ite_eq_left hr]; exact named_seen hj (by simp [hrest.1]), hrest⟩
  · next hr =>
      rw [ite_eq_right hr]
      cases hT : named (seen outside A.modules.items n) .type x with
      | some k =>
          rw [hT, Option.some_or, Option.some.injEq] at hi
          subst hi
          have hT := seen_named (hA.names n) hT
          obtain ⟨j, hj, hrest⟩ := item_kept h hT hp
          exact ⟨.type, j, hT, hj, by
            rw [show named (seen outside B.modules.items n) .type x = some j from
              named_seen hj (by simp [hrest.1])]; rfl, hrest⟩
      | none =>
          rw [hT, Option.none_or] at hi
          have hi' := seen_named (hA.names n) hi
          obtain ⟨j, hj, hrest⟩ := item_kept h hi' hp
          refine ⟨.value, j, hi', hj, ?_, hrest⟩
          cases hB : named (seen outside B.modules.items n) .type x with
          | none => rw [Option.none_or]; exact named_seen hj (by simp [hrest.1])
          | some k =>
              have hkp := seen_pub hB' (named_mem hB).1
              have hB := seen_named (hB'.names n) hB
              have ha : A.api.entry (.item n .type x) = none := by
                simp only [Package.api, Package.entry]
                cases hk' : named (A.modules.items n) .type x with
                | none => rfl
                | some k' =>
                    simp only [Option.bind_some, Package.entryOf, ite_eq_right_iff, reduceCtorEq]
                    intro hp'
                    have hs : named (seen outside A.modules.items n) .type x = some k' :=
                      named_seen hk' (by simp [hp'])
                    rw [hs] at hT
                    cases hT
              have hv : Entry.isValue (A.api.entry (.item n .value x)) = true := by
                have hs := (named_mem hi').2.2
                have hm := hm (by simpa using hr)
                simp only [Package.api, Package.entry, hi', Option.bind_some, Package.entryOf, hp,
                  ite_true]
                revert hs hm
                unfold Item.space
                cases i.kind <;> simp [Kind.space, Kind.hasMembers, Entry.isValue]
              have hb : (B.api.entry (.item n .type x)).isSome = true := by
                simp [Package.api, Package.entry, hB, Package.entryOf, hkp]
              have := (Api.keeps_iff.mp h).2.1 (.item n .type x)
              simp [Api.takes, ha, hv, hb] at this

/-- A path that named a `pub` item of a version names the same item of the next. -/
theorem walk_kept {A B : Package S} (hA : A.Ok) (hB' : B.Ok) (h : A.api.change B.api ≠ .major)
    (hh : HidesNothing A B) {s : Space} {home : ModName} {i : Item (Decl S)}
    {rest : List String} (hp : i.isPub = true) :
    ∀ {p : List String} {n : ModName},
      walk A.modules.items A.modules.isNamespace outside s n p = .item home i rest →
      ∃ s' j, named (A.modules.items home) s' i.name = some i ∧
        named (B.modules.items home) s' i.name = some j ∧
        walk B.modules.items B.modules.isNamespace outside s n p = .item home j rest ∧
        j.isPub = true ∧ j.kind = i.kind ∧ i.decl.change j.decl ≠ .major
  | [], _, e => by simp [walk] at e
  | x :: p, n, e => by
      unfold walk at e
      cases hk : pick (seen outside A.modules.items n) s p x with
      | some k =>
          rw [hk] at e
          obtain ⟨rfl, rfl, rfl⟩ := ofItem_item e
          obtain ⟨s', j, hiA, hB, hpick, hj, hkind, hc⟩ := pick_kept hA hB' h hk hp fun hr => by
            simp only [ofItem, hp] at e
            split at e
            · simp at e
            · split at e
              · simp at e
              · next hw => simpa [hr] using hw
          have hx := (named_mem hiA).2.1
          refine ⟨s', j, hx ▸ hiA, hx ▸ hB, ?_, hj, hkind, hc⟩
          unfold walk
          rw [hpick]
          simp only [ofItem, hp, hj, hkind] at e ⊢
          split at e
          · simp at e
          · split at e
            · simp at e
            · next h1 h2 => rw [ite_eq_right h1, ite_eq_right h2]
      | none =>
          rw [hk] at e
          dsimp only at e
          split at e
          · next hr =>
              obtain ⟨s', j, hiA, hB, hw, hrest⟩ := walk_kept hA hB' h hh hp e
              refine ⟨s', j, hiA, hB, ?_, hrest⟩
              have : pick (seen outside B.modules.items n) s p x = none := by
                refine (pick_none hr.1).mpr fun j hj hx => ?_
                have := hh n j hj fun k hk' => hx ▸ (pick_none hr.1).mp hk k hk'
                rw [hx, hr.2] at this
                exact absurd this (by simp)
              unfold walk
              rw [this]
              dsimp only
              rw [ite_eq_left ⟨hr.1, namespace_kept h hr.2⟩]
              exact hw
          · repeat' split at e
            all_goals cases e

theorem PathUse.kept {A B : Package S} (hA : A.Ok) (h : A.api.change B.api ≠ .major)
    (hh : HidesNothing A B) (hp : ProofsKept A B) (hB : B.Ok) {u : PathUse S}
    (hu : u.Checks A) : u.Checks B := by
  obtain ⟨i, hw, hpub, hname, hkind, hneed⟩ := hu
  obtain ⟨s', j, hiA, hBj, hwB, hj, hk, hc⟩ := walk_kept hA hB h hh hpub hw
  refine ⟨j, hwB, hj, (named_mem hBj).2.1.trans hname, hk.trans hkind, ?_⟩
  exact Decl.meets_keeps hc (hp _ _ _ _ _ hiA hBj)
    (fun p ns hns => hB.methods _ j (named_mem hBj).1 p ns hns) hneed

end Stilt.Names
