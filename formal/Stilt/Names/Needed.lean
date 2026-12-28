import Stilt.Names.Releases

/-!
# What each new major version is for

`compatible` says that a version which needs no new major version breaks no caller. This
file is the other half: each change for which versions.change-needed asks a new major
version breaks some caller that checked. For an item, a member and an impl, what is lost is
a need that the old one met and the new one doesn't (`Decl.Loses`), and the caller is one
use of it.

Three changes of the list have no such caller here. A trait that gains a method with a default body
still meets every need (`defaulted_method`): what it can break is a call or an impl of the same
name. A package that performs `io` and gains a capability is granted it already, since a manifest
that grants `io` grants every capability (`granted_already`). And a fact that a function gains and
verification proves away breaks no limit yet (`proved_fact`): the rule asks for a major version all
the same, so that a later version that loses the proof isn't the first to say so.
-/

namespace Stilt.Names

variable {S : Type}

/-- The first item gives something that the second doesn't. -/
def Decl.Loses (d e : Decl S) : Prop := ∃ n, d.meets n ∧ ¬e.meets n

/-- A changed signature. -/
theorem loses_signature {s t : S} {f g : Facts} (h : s ≠ t) :
    (Decl.fn s f).Loses (.fn t g) :=
  ⟨.fn s [] false, ⟨rfl, by simp [Facts.within]⟩, fun hn => h hn.1.symm⟩

/-- A gained fact, which verification doesn't prove away: a caller limited by it fails. -/
theorem loses_fact {s : S} {f g : Facts} {x : Fact} (hf : x ∉ f.has) (hg : x ∈ g.has)
    (hp : x ∉ g.proved) : (Decl.fn s f).Loses (.fn s g) :=
  ⟨.fn s [x] false, ⟨rfl, by simp [Facts.within, hf]⟩,
    fun hn => hp (hn.2.1 x (by simp) hg)⟩

/-- A stored call open for one more limit: a use as a value of a type that names the limit
fails. -/
theorem loses_stored {s : S} {f g : Facts} {x : Fact} (hf : x ∉ f.has)
    (hs : x ∉ f.stored) (hg : x ∈ g.stored) : (Decl.fn s f).Loses (.fn s g) :=
  ⟨.fn s [x] true, ⟨rfl, by simp [hf], by simp [hs]⟩,
    fun hn => hn.2.2 rfl x (by simp) hg⟩

/-- A changed type, variant, constant's type, effect or macro. -/
theorem loses_shape {s t : S} (h : s ≠ t) : (Decl.shape s).Loses (.shape t) :=
  ⟨.shape s, rfl, fun hn => h hn.symm⟩

/-- A trait's parameters changed: every impl of it that checked fails. -/
theorem loses_params {p q : S} {ms ns : List (Method S)} (h : p ≠ q)
    (hu : ∃ n : Need S, (Decl.trait p ms).meets n ∧ ∃ written w v, n = .impl p written w v) :
    (Decl.trait p ms).Loses (.trait q ns) := by
  obtain ⟨_, hn, written, w, v, rfl⟩ := hu
  exact ⟨_, hn, fun hq => h hq.1.symm⟩

/-- A trait's method removed, or its signature changed: a call through a bound fails. -/
theorem loses_method {p q : S} {ms ns : List (Method S)} {m : Method S} (hm : m ∈ ms)
    (h : ∀ n ∈ ns, n.name = m.name → n.sig ≠ m.sig) : (Decl.trait p ms).Loses (.trait q ns) :=
  ⟨.method m.name m.sig, ⟨m, hm, rfl, rfl⟩, fun ⟨n, hn, he, hs⟩ => h n hn he hs⟩

/-- The methods that an impl gives when it leaves out those of some names. -/
def writtenBut (ms : List (Method S)) (leaves : Method S → Bool) : List (String × S) :=
  (ms.filter fun m => !leaves m).map fun m => (m.name, m.sig)

/-- An impl that writes every method but some that have a default body checks. -/
theorem written_checks {p : S} {ms : List (Method S)} {leaves : Method S → Bool}
    {w : List Fact}
    (hd : ∀ m ∈ ms, leaves m = true → ∃ f, m.default = some f ∧ f.within w false) :
    (Decl.trait p ms).meets (.impl p (writtenBut ms leaves) w false) := by
  refine ⟨rfl, fun m hm hn => ?_, fun g hg => ?_, fun m hm hno f hf => ?_⟩
  · refine ⟨(m.name, m.sig), List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩, rfl⟩
    cases hl : leaves m with
    | false => rfl
    | true =>
        obtain ⟨f, hf, _⟩ := hd m hm hl
        rw [hn] at hf; cases hf
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    exact ⟨m, (List.mem_filter.mp hm).1, rfl, rfl⟩
  · cases hl : leaves m with
    | false =>
        exact absurd rfl (hno (m.name, m.sig)
          (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp [hl]⟩, rfl⟩))
    | true =>
        obtain ⟨g, hg, hw⟩ := hd m hm hl
        rw [hg, Option.some.injEq] at hf
        exact hf ▸ hw

/-- A method added to a trait, with no default body: an impl that gave all of the trait's
methods lacks one. -/
theorem loses_added {p q : S} {ms ns : List (Method S)} {n : Method S} (hn : n ∈ ns)
    (hd : n.default = none) (h : ∀ m ∈ ms, m.name ≠ n.name) :
    (Decl.trait p ms).Loses (.trait q ns) := by
  refine ⟨_, written_checks (leaves := fun _ => false) (w := []) (by simp), fun hm => ?_⟩
  obtain ⟨g, hg, he⟩ := hm.2.1 n hn hd
  obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hg
  exact h m (List.mem_filter.mp hmem).1 he

/-- A default body lost: an impl that left the method to it lacks one. -/
theorem loses_default {p q : S} {ms ns : List (Method S)} {m n : Method S}
    (hu : ms.Pairwise fun a b => ¬(a.name = b.name)) (hm : m ∈ ms) (hn : n ∈ ns)
    (he : n.name = m.name) (hd : m.default ≠ none) (hd' : n.default = none) :
    (Decl.trait p ms).Loses (.trait q ns) := by
  refine ⟨_, written_checks (leaves := (·.name = m.name)) (w := []) ?_, fun h => ?_⟩
  · intro k hk hl
    have hkm : k = m := eq_of_pairwise (R := fun a b : Method S => a.name = b.name)
      (fun _ _ e => e.symm) hu hk hm (by simpa using hl)
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hd
    exact ⟨f, hkm ▸ hf, by simp [Facts.within]⟩
  · obtain ⟨g, hg, hge⟩ := h.2.1 n hn hd'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have := (List.mem_filter.mp hk).2
    exact absurd (show k.name = m.name from hge.trans he) (by simpa using this)

/-- A default body that gains a fact: an impl that left the method to it, whose methods a
caller limits by the fact, fails. -/
theorem loses_default_fact {p q : S} {ms ns : List (Method S)} {m n : Method S} {f g : Facts}
    {x : Fact} (hu : ms.Pairwise fun a b => ¬(a.name = b.name)) (hm : m ∈ ms) (hn : n ∈ ns)
    (he : n.name = m.name) (hf : m.default = some f) (hg : n.default = some g)
    (hx : x ∉ f.has) (hx' : x ∈ g.has) (hp : x ∉ g.proved) :
    (Decl.trait p ms).Loses (.trait q ns) := by
  refine ⟨_, written_checks (leaves := (·.name = m.name)) (w := [x]) ?_, fun h => ?_⟩
  · intro k hk hl
    have hkm : k = m := eq_of_pairwise (R := fun a b : Method S => a.name = b.name)
      (fun _ _ e => e.symm) hu hk hm (by simpa using hl)
    exact ⟨f, hkm ▸ hf, by simp [Facts.within, hx]⟩
  · refine hp ((h.2.2.2 n hn (fun w hw e => ?_) g hg).1 x (by simp) hx')
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    exact absurd (show k.name = m.name from e.trans he) (by simpa using (List.mem_filter.mp hk).2)

/-! ## The callers -/

/-- An item that goes, or that loses something, breaks the caller that names it and needs
that. -/
theorem item_breaks [Signature S] {A B : Package S} (hB : B.Ok) {n : ModName} {x : String}
    {i : Item (Decl S)}
    (hi : named (A.modules.items n) i.space x = some i) (hp : i.isPub = true)
    (h : ∀ j, named (B.modules.items n) i.space x = some j → j.isPub = true →
      j.kind = i.kind → i.decl.Loses j.decl)
    (hself : ∃ d, i.decl.meets d) : ∃ c : Caller S, c.Checks A ∧ ¬c.Checks B := by
  have one (Q : Package S) (k : Item (Decl S)) (hk : named (Q.modules.items n) i.space x =
      some k) (hkp : k.isPub = true) : walk Q.modules.items Q.modules.isNamespace outside
        i.space n [x] = .item n k [] := by
    have : named (seen outside Q.modules.items n) i.space x = some k :=
      named_seen hk (by simp [hkp])
    have : pick (seen outside Q.modules.items n) i.space [] x = some k := by
      simpa [pick] using this
    simp [walk, this, ofItem, hkp]
  have need : ∃ d, i.decl.meets d ∧ ∀ j, named (B.modules.items n) i.space x = some j →
      j.isPub = true → j.kind = i.kind → ¬j.decl.meets d := by
    cases hb : named (B.modules.items n) i.space x with
    | none => obtain ⟨d, hd⟩ := hself; exact ⟨d, hd, by simp⟩
    | some j =>
        by_cases hj : j.isPub = true ∧ j.kind = i.kind
        · obtain ⟨d, hd, hnd⟩ := h j hb hj.1 hj.2
          exact ⟨d, hd, fun k hk _ _ => by cases hk; exact hnd⟩
        · obtain ⟨d, hd⟩ := hself
          exact ⟨d, hd, fun k hk hkp hkk => by cases hk; exact absurd ⟨hkp, hkk⟩ hj⟩
  obtain ⟨d, hd, hno⟩ := need
  refine ⟨{ paths := [⟨n, [x], i.space, n, i.name, i.kind, [], d⟩] },
    ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩, fun hc => ?_⟩
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨i, one A i hi hp, hp, rfl, rfl, hd⟩
  · obtain ⟨j, hj, hjp, _, hjk, hjd⟩ := hc.paths _ (List.mem_singleton.mpr rfl)
    simp only [walk] at hj
    split at hj
    · next k hk =>
        obtain ⟨_, rfl, _⟩ := ofItem_item hj
        have hk : named (seen outside B.modules.items n) i.space x = some k := by
          simpa [pick] using hk
        exact hno k (seen_named (hB.names n) hk) hjp hjk hjd
    · repeat' split at hj
      all_goals first | cases hj | simp_all

/-- A function or a constant of a type that goes, or that loses something, breaks the caller
that names it as `T.x` and needs that. So does a type that goes with its members. -/
theorem member_breaks [Signature S] {A B : Package S} {t : ModName × String} {x : String}
    {i : Item (Decl S)} (hs : A.seesType t = true)
    (hi : named (A.membersOf t) .value x = some i) (hp : i.isPub = true)
    (h : B.seesType t = true → ∀ j, named (B.membersOf t) .value x = some j →
      j.isPub = true → i.decl.Loses j.decl)
    (hself : ∃ d, i.decl.meets d) : ∃ c : Caller S, c.Checks A ∧ ¬c.Checks B := by
  have need : ∃ d, i.decl.meets d ∧ (B.seesType t = true → ∀ j,
      named (B.membersOf t) .value x = some j → j.isPub = true → ¬j.decl.meets d) := by
    by_cases hb : B.seesType t = true ∧
        ∃ j, named (B.membersOf t) .value x = some j ∧ j.isPub = true
    · obtain ⟨hsb, j, hj, hjp⟩ := hb
      obtain ⟨d, hd, hnd⟩ := h hsb j hj hjp
      exact ⟨d, hd, fun _ k hk _ => by rw [hj, Option.some.injEq] at hk; exact hk ▸ hnd⟩
    · obtain ⟨d, hd⟩ := hself
      exact ⟨d, hd, fun hsb j hj hjp => absurd ⟨hsb, j, hj, hjp⟩ hb⟩
  obtain ⟨d, hd, hno⟩ := need
  refine ⟨{ members := [⟨t, x, d⟩] },
    ⟨by simp, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩, fun hc => ?_⟩
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨hs, i, hi, hp, hd⟩
  · obtain ⟨hsb, j, hj, hjp, hjd⟩ := hc.members _ (List.mem_singleton.mpr rfl)
    exact hno hsb j hj hjp hjd

/-- A module that goes, or whose tier rises, breaks a caller that imports it, checked by an
implementation of its old tier (program.unsupported-tiers). -/
theorem module_breaks [Signature S] {A B : Package S} {m : ModName}
    (hm : m ∈ A.modules.map (·.name)) (h : m ∈ B.modules.map (·.name) → ¬B.tier m ≤ A.tier m) :
    ∃ c : Caller S, c.Checks A ∧ ¬c.Checks B :=
  ⟨{ imports := [m], supports := A.tier m },
    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by
      intro k hk
      simp only [List.mem_singleton] at hk
      subst hk
      exact ⟨hm, Nat.le_refl _⟩, by simp⟩,
    fun hc => h (hc.imports m (List.mem_singleton.mpr rfl)).1
      (hc.imports m (List.mem_singleton.mpr rfl)).2⟩

/-- An impl that goes, or whose type or bounds change, breaks the caller whose type met a
bound by it. -/
theorem impl_breaks [Signature S] {A B : Package S} {k : Impl S} (hk : k ∈ A.impls)
    (h : ∀ l ∈ B.impls, l.trait = k.trait → l.type = k.type → l.entry.head ≠ k.entry.head) :
    ∃ c : Caller S, c.Checks A ∧ ¬c.Checks B := by
  refine ⟨{ bounds := [⟨k.trait, k.type, k.entry.head, []⟩] },
    ⟨by simp, by simp, ?_, by simp, by simp, by simp, by simp, by simp⟩, fun hc => ?_⟩
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨k, hk, rfl, rfl, rfl, by simp⟩
  · obtain ⟨l, hl, ht, hy, hh, _⟩ := hc.bounds _ (List.mem_singleton.mpr rfl)
    exact h l hl ht hy hh

/-- Own code that gains a capability, starts to perform `io` or holds an `unsafe` block breaks the
caller whose manifest grants what the version before had and no more: the narrowest grant, which
E0608 offers (packages.ungranted-effects, facts.ungranted-capabilities). -/
theorem world_breaks [Signature S] {A B : Package S} {o : Own} (ho : o ∈ B.own) (ha : o ∉ A.own)
    (hio : .io ∈ A.own → ∀ c, o ≠ .cap c) : ∃ c : Caller S, c.Checks A ∧ ¬c.Checks B := by
  refine ⟨{ grants := narrowest A.own }, ⟨by simp, by simp, by simp, by simp, by simp, by simp, by
    simp, narrowest_enough A.own⟩, fun hc => ?_⟩
  rcases narrowest_allows.mp (ungranted_nil.mp hc.grants o ho) with h | ⟨h, c, hc⟩
  · exact ha h
  · exact hio h c hc

/-! ## The three changes that break no caller here -/

/-- A manifest that grants what a package had, `io` among it, grants every capability that it gains
(facts.capability-grants). The version needs a new major number all the same
(versions.change-needed). -/
theorem granted_already {may : List Grant} {own : List Own} (h : ungranted may own = [])
    (hio : .io ∈ own) (c : Capability) : ungranted may (own ++ [.cap c]) = [] := by
  rw [ungranted_nil] at *
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact h o ho
  · rw [List.mem_singleton.mp ho]
    exact narrowest_least (ungranted_nil.mpr h) (narrowest_allows.mpr (.inr ⟨hio, c, rfl⟩))

/-- A trait that gains a method with a default body that has no fact meets every need that
it met. The version needs a new major number all the same (versions.change-needed). -/
theorem defaulted_method [DecidableEq S] {p : S} {ms : List (Method S)} {x : String} {s : S}
    (hx : ∀ m ∈ ms, m.name ≠ x) :
    ¬(Decl.trait p ms).Loses (.trait p (ms ++ [⟨x, s, some {}⟩])) ∧
      (Decl.trait p ms).change (.trait p (ms ++ [⟨x, s, some {}⟩])) = .major := by
  constructor
  · rintro ⟨n, hn, hno⟩
    apply hno
    cases n with
    | impl q written w v =>
        obtain ⟨hq, h1, h2, h3⟩ := hn
        refine ⟨hq, fun m hm hd => ?_, fun g hg => ?_, fun m hm hw f hf => ?_⟩
        · rcases List.mem_append.mp hm with hm | hm
          · exact h1 m hm hd
          · simp only [List.mem_singleton] at hm
            subst hm; cases hd
        · obtain ⟨m, hm, he⟩ := h2 g hg
          exact ⟨m, List.mem_append_left _ hm, he⟩
        · rcases List.mem_append.mp hm with hm | hm
          · exact h3 m hm hw f hf
          · simp only [List.mem_singleton] at hm
            subst hm
            simp only [Option.some.injEq] at hf
            subst hf
            simp [Facts.within]
    | method y t =>
        obtain ⟨m, hm, he⟩ := hn
        exact ⟨m, List.mem_append_left _ hm, he⟩
    | _ => exact absurd hn (by simp [Decl.meets])
  · refine Decidable.byContradiction fun h => ?_
    have h : methodsChange ms (ms ++ [⟨x, s, some {}⟩]) ≠ .major := fun hc =>
      h (Change.max_eq_major.mpr (.inr hc))
    obtain ⟨m, hm, he⟩ := (methodsKeep_iff.mp h).2 ⟨x, s, some {}⟩ (by simp)
    exact hx m hm he

/-- A gained fact that verification proves away stays within every limit of a call. -/
theorem proved_fact {s : S} {x : Fact} {w : List Fact} :
    (Decl.fn s { has := [x], proved := [x] }).meets (.fn s w false) :=
  ⟨rfl, fun y _ hy => hy, by simp⟩

end Stilt.Names
