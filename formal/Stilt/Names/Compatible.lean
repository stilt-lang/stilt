import Stilt.Names.Callers

/-!
# A compatible version breaks no caller

versions.change-needed rests on one test: a version that needs no new major version breaks
no code that checked against the version before it. The Reference gives three exceptions
(versions.minor-changes-that-break). `compatible` proves the test, for the callers of
`Stilt.Names.Callers`, under conditions that say what the exceptions are:

- `HidesNothing`: no added item hides a child module (program.child-modules), and no added
  type has the name of a constant or a variant that was there (declarations.name-lookup);
- `MethodUse.Unmoved`: the type of a receiver gains no function of the called method's name,
  and no impl of a trait in scope that gives one (traits.method-resolution);
- no type for which the caller implements a trait gains a function of the method's name
  (traits.name-clashes);
- `ProofsKept`: a proof that a limit relied on is still there (versions.lost-proofs).

Under them each path names the item that it did and each call runs what it did: the theorem
gives the caller's checks against what it read before, so nothing changes meaning either.
`Stilt.Names.Breaks` shows that each condition is needed, with a version that needs no new
major version and breaks a caller without it.
-/

namespace Stilt.Names

variable {S : Type} [DecidableEq S]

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
  | .trait ms, .trait ns => ∀ m ∈ ms, ∀ n ∈ ns, m.name = n.name →
      ∀ f g, m.default = some f → n.default = some g → f.ProofsKept g
  | _, _ => True

/-- An item whose change needs no new major version still gives what code needed of it:
its signature, its freedom from the limited facts, and for a trait the methods that an impl
must give and may leave out (versions.change-needed). -/
theorem Decl.meets_keeps {d e : Decl S} (h : d.change e ≠ .major) (hp : d.ProofsKept e)
    (hu : ∀ ns, e = .trait ns → ns.Pairwise fun a b => ¬(a.name = b.name))
    {n : Need S} (hn : d.meets n) : e.meets n := by
  rcases Decl.keeps_iff.mp h with ⟨s, f, g, rfl, rfl, hc⟩ | ⟨ms, ns, rfl, rfl, hc⟩ |
    ⟨s, rfl, rfl⟩
  · cases n with
    | fn t w v => exact ⟨hn.1, Facts.within_keeps hc hp hn.2⟩
    | _ => exact absurd hn (by simp [Decl.meets])
  · obtain ⟨hold, hnew⟩ := methodsKeep_iff.mp hc
    have one : ∀ {a b : Method S}, a ∈ ns → b ∈ ns → a.name = b.name → a = b :=
      fun ha hb he => eq_of_pairwise (R := fun a b : Method S => a.name = b.name)
        (fun _ _ e => e.symm) (hu ns rfl) ha hb he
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
    | impl written w v =>
        obtain ⟨h1, h2, h3⟩ := hn
        refine ⟨fun b hb hd => ?_, fun g hg => ?_, fun b hb hno g hd => ?_⟩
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

/-- What a version adds takes no path of another package: no item that is new under its
name hides a namespace that was there, and no type that is new under its name has the name
of a value that was there. The items count whether they are `pub` or not. -/
structure HidesNothing (A B : Package S) : Prop where
  child : ∀ n, ∀ i ∈ B.modules.items n, (∀ j ∈ A.modules.items n, j.name ≠ i.name) →
    A.modules.isNamespace (n ++ [i.name]) = false
  value : ∀ n, ∀ i ∈ B.modules.items n, i.space = .type →
    named (A.modules.items n) .type i.name = none →
    named (A.modules.items n) .value i.name = none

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

omit [DecidableEq S] in
theorem named_none {is : List (Item (Decl S))} {s : Space} {x : String}
    (h : ∀ i ∈ is, i.name ≠ x) : named is s x = none :=
  List.find?_eq_none.mpr fun i hi => by simp [h i hi]

/-- What a path picks in a module of a version, when it is `pub`, it picks in the next: the
item of the same name, in the same namespace, though a member follows. -/
theorem pick_kept {A B : Package S} (h : A.api.change B.api ≠ .major)
    (hh : HidesNothing A B) {n : ModName} {s : Space} {rest : List String} {x : String}
    {i : Item (Decl S)} (hi : pick (A.modules.items n) s rest x = some i)
    (hp : i.isPub = true) :
    ∃ s' j, named (A.modules.items n) s' x = some i ∧
      named (B.modules.items n) s' x = some j ∧
      pick (B.modules.items n) s rest x = some j ∧ j.isPub = true ∧ j.kind = i.kind ∧
      i.decl.change j.decl ≠ .major := by
  unfold pick at hi ⊢
  split at hi
  · next hr =>
      obtain ⟨j, hj, hrest⟩ := item_kept h hi hp
      exact ⟨s, j, hi, hj, by rw [ite_eq_left hr]; exact hj, hrest⟩
  · next hr =>
      rw [ite_eq_right hr]
      cases hT : named (A.modules.items n) .type x with
      | some k =>
          rw [hT, Option.some_or, Option.some.injEq] at hi
          subst hi
          obtain ⟨j, hj, hrest⟩ := item_kept h hT hp
          exact ⟨.type, j, hT, hj, by rw [hj]; rfl, hrest⟩
      | none =>
          rw [hT, Option.none_or] at hi
          obtain ⟨j, hj, hrest⟩ := item_kept h hi hp
          refine ⟨.value, j, hi, hj, ?_, hrest⟩
          cases hB : named (B.modules.items n) .type x with
          | none => rw [Option.none_or]; exact hj
          | some k =>
              obtain ⟨hk, hkx, hks⟩ := named_mem hB
              have := hh.value n k hk hks (hkx ▸ hT)
              rw [hkx, hi] at this
              simp at this

/-- A path that named a `pub` item of a version names the same item of the next. -/
theorem walk_kept {A B : Package S} (h : A.api.change B.api ≠ .major)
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
      cases hk : pick (A.modules.items n) s p x with
      | some k =>
          rw [hk] at e
          obtain ⟨rfl, rfl, rfl⟩ := ofItem_item e
          obtain ⟨s', j, hA, hB, hpick, hj, hkind, hc⟩ := pick_kept h hh hk hp
          have hx := (named_mem hA).2.1
          refine ⟨s', j, hx ▸ hA, hx ▸ hB, ?_, hj, hkind, hc⟩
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
          cases ha : (A.modules.items n).any (·.name == x) with
          | true => simp [ha] at e
          | false =>
              cases hn : A.modules.isNamespace (n ++ [x]) with
              | false => simp [ha, hn] at e
              | true =>
                  simp only [ha, hn, ite_true, ite_false, Bool.false_eq_true] at e
                  have noA : ∀ j ∈ A.modules.items n, j.name ≠ x := by simpa using ha
                  have noB : ∀ j ∈ B.modules.items n, j.name ≠ x := fun j hj hjx => by
                    have := hh.child n j hj fun k hk => hjx ▸ noA k hk
                    rw [hjx, hn] at this
                    exact absurd this (by simp)
                  obtain ⟨s', j, hA, hB, hw, hrest⟩ := walk_kept h hh hp e
                  refine ⟨s', j, hA, hB, ?_, hrest⟩
                  unfold walk
                  have : pick (B.modules.items n) s p x = none := by
                    simp [pick, named_none noB]
                  rw [this]
                  have : (B.modules.items n).any (·.name == x) = false := by simpa using noB
                  simp only [this, namespace_kept h hn, ite_true, ite_false,
                    Bool.false_eq_true]
                  exact hw

theorem PathUse.kept {A B : Package S} (h : A.api.change B.api ≠ .major)
    (hh : HidesNothing A B) (hp : ProofsKept A B) (hB : B.Ok) {u : PathUse S}
    (hu : u.Checks A) : u.Checks B := by
  obtain ⟨i, hw, hpub, hname, hkind, hneed⟩ := hu
  obtain ⟨s', j, hA, hBj, hwB, hj, hk, hc⟩ := walk_kept h hh hpub hw
  refine ⟨j, hwB, hj, (named_mem hBj).2.1.trans hname, hk.trans hkind, ?_⟩
  exact Decl.meets_keeps hc (hp _ _ _ _ _ hA hBj)
    (fun ns hns => hB.methods _ j (named_mem hBj).1 ns hns) hneed

end Stilt.Names
