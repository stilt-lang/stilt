import Stilt.Recovery.Splice

/-!
# The part that a diagnostic is in

A diagnostic names the smallest part that holds its primary span (edits.diagnostic-addresses), so
that whoever reads it can edit that part. `partAt` finds it from the file's tree, going down
through the groups. `partAt_holds` proves that the part found has an address and holds the whole
span, and `partAt_smallest` that every other part which holds the span has the found one within it.
So the part is the body when the span lies in a body, and the declaration when the span lies in its
signature, and a span that no part holds has none (`partAt_none_iff`).
-/

namespace Stilt.Recovery.Edits

/-- A span: the characters before it, and how many it has, at least one. -/
structure Span where
  start : Nat
  length : Nat
  some : 0 < length

/-- The span as a node counts it that begins after `k` characters. -/
def Span.after (s : Span) (k : Nat) : Span := { s with start := s.start - k }

mutual

/-- Where the smallest part is that holds a span, if one does. -/
def Node.partAt : Node → Span → Option Place
  | .text _, _ => none
  | .group a ns, s =>
    match partsAt ns s with
    | some p => some p
    | none => if a.isSome ∧ s.start + s.length ≤ (sources ns).length then some [] else none

/-- The same among nodes one after the other. -/
def partsAt : List Node → Span → Option Place
  | [], _ => none
  | n :: ns, s =>
    if s.start < n.source.length then (n.partAt s).map (0 :: ·)
    else match partsAt ns (s.after n.source.length) with
      | some (k :: p) => some ((k + 1) :: p)
      | _ => none

end

/-- How many characters come before the node at a place. -/
def Node.offset : Node → Place → Nat
  | _, [] => 0
  | .text _, _ :: _ => 0
  | .group _ ns, k :: p => (sources (ns.take k)).length + ((ns[k]?).map (·.offset p)).getD 0

/-- The part at a place, with an address, holds a span. -/
def Node.Holds (n : Node) (p : Place) (s : Span) : Prop :=
  ∃ a ns, n.at p = some (.group (some a) ns) ∧ n.offset p ≤ s.start ∧
    s.start + s.length ≤ n.offset p + (sources ns).length

/-- What a part of the first node holds, and of the others. -/
theorem holds_first {a : Option Addr} {n : Node} {ns : List Node} {p : Place} {s : Span} :
    (Node.group a (n :: ns)).Holds (0 :: p) s ↔ n.Holds p s := by
  simp [Node.Holds, Node.at, Node.offset, sources]

theorem holds_later {a b : Option Addr} {n : Node} {ns : List Node} {k : Nat} {p : Place} {s : Span}
    (hs : n.source.length ≤ s.start) :
    (Node.group a (n :: ns)).Holds ((k + 1) :: p) s ↔
      (Node.group b ns).Holds (k :: p) (s.after n.source.length) := by
  simp only [Node.Holds, Node.at, Node.offset, List.getElem?_cons_succ, List.take_succ_cons,
    sources, List.length_append, Span.after]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => ?_
  omega

/-- A node within another begins after what is before it, and ends within it. -/
theorem offset_within : ∀ {n m : Node} {p : Place}, n.at p = some m →
    n.offset p + m.source.length ≤ n.source.length
  | n, m, [], h => by cases n <;> cases h <;> simp [Node.offset]
  | .text _, _, _ :: _, h => by simp [Node.at] at h
  | .group a ns, m, k :: p, h => by
    simp only [Node.at, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    have := offset_within h
    obtain ⟨hk, hc'⟩ := List.getElem?_eq_some_iff.1 hc
    have hs : ns = ns.take k ++ c :: ns.drop (k + 1) := by
      rw [← hc', List.getElem_cons_drop, List.take_append_drop]
    simp only [Node.offset, hc, Option.map_some, Option.getD_some, Node.source]
    conv => rhs; rw [hs]
    simp only [sources_append, sources, List.length_append]
    omega

mutual

theorem partAt_spec : ∀ (n : Node) (s : Span),
    (∀ p, n.partAt s = some p → n.Holds p s) ∧
      ∀ q, n.Holds q s → ∃ p, n.partAt s = some p ∧ q <+: p
  | .text t, s => by
    refine ⟨fun p h => (nomatch h), fun q ⟨a, ns, h, _⟩ => ?_⟩
    cases q <;> simp [Node.at] at h
  | .group a ns, s => by
    obtain ⟨h1, h2⟩ := partsAt_spec a ns s
    constructor
    · intro p h
      simp only [Node.partAt] at h
      split at h
      · rename_i q hq
        cases h
        exact (h1 _ hq).1
      · split at h
        · rename_i ha
          cases h
          obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 ha.1
          exact ⟨b, ns, rfl, Nat.zero_le _, by simpa [Node.offset] using ha.2⟩
        · cases h
    · intro q hq
      simp only [Node.partAt]
      cases q with
      | nil =>
        cases hp : partsAt ns s with
        | some p => exact ⟨p, rfl, List.nil_prefix⟩
        | none =>
          obtain ⟨b, ms, h, _, hl⟩ := hq
          cases h
          exact ⟨[], by simpa [Node.offset] using hl, List.nil_prefix⟩
      | cons k q =>
        obtain ⟨p, hp, hq⟩ := h2 _ _ hq
        exact ⟨p, by rw [hp], hq⟩

theorem partsAt_spec (a : Option Addr) : ∀ (ns : List Node) (s : Span),
    (∀ p, partsAt ns s = some p → (Node.group a ns).Holds p s ∧ p ≠ []) ∧
      ∀ k q, (Node.group a ns).Holds (k :: q) s → ∃ p, partsAt ns s = some p ∧ k :: q <+: p
  | [], s => by
    refine ⟨fun p h => (nomatch h), fun k q ⟨_, _, h, _⟩ => ?_⟩
    simp [Node.at] at h
  | n :: ns, s => by
    by_cases hs : s.start < n.source.length
    · obtain ⟨h1, h2⟩ := partAt_spec n s
      simp only [partsAt, hs, ite_true, Option.map_eq_some_iff]
      constructor
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨holds_first.2 (h1 p hp), nofun⟩
      · intro k q h
        cases k with
        | zero =>
          obtain ⟨p, hp, hq⟩ := h2 q (holds_first.1 h)
          exact ⟨0 :: p, ⟨p, hp, rfl⟩, by simpa using hq⟩
        | succ k =>
          obtain ⟨b, ms, _, ho, _⟩ := h
          have : n.source.length ≤ (Node.group a (n :: ns)).offset ((k + 1) :: q) := by
            simp only [Node.offset, List.take_succ_cons, sources, List.length_append]
            omega
          omega
    · have hs' : n.source.length ≤ s.start := Nat.not_lt.1 hs
      obtain ⟨h1, h2⟩ := partsAt_spec a ns (s.after n.source.length)
      simp only [partsAt, hs, ite_false]
      constructor
      · intro p h
        split at h
        · rename_i k p' hp
          cases h
          exact ⟨(holds_later hs').2 (h1 _ hp).1, nofun⟩
        · cases h
      · intro k q h
        cases k with
        | zero =>
          obtain ⟨_, _, hat, _, hl⟩ := holds_first.1 h
          have hw := offset_within hat
          have := s.some
          simp only [Node.source] at hw
          omega
        | succ k =>
          obtain ⟨p, hp, hq⟩ := h2 k q ((holds_later hs').1 h)
          obtain ⟨_, hne⟩ := h1 p hp
          cases p with
          | nil => exact absurd rfl hne
          | cons k' p =>
            rw [hp]
            refine ⟨_, rfl, ?_⟩
            simp only [List.cons_prefix_cons, Nat.add_right_cancel_iff] at hq ⊢
            exact hq

end

/-- **A diagnostic's part has an address and holds the whole of its span**
(edits.diagnostic-addresses). -/
theorem partAt_holds {n : Node} {s : Span} {p : Place} (h : n.partAt s = some p) : n.Holds p s :=
  (partAt_spec n s).1 p h

/-- **It is the smallest part that does** (edits.diagnostic-addresses): every part that holds the
span is the one found, or has it within it. So the part is a body when the span lies in one. -/
theorem partAt_smallest {n : Node} {s : Span} {q : Place} (h : n.Holds q s) :
    ∃ p, n.partAt s = some p ∧ q <+: p := (partAt_spec n s).2 q h

/-- **A diagnostic has no address exactly when no part holds its span**
(edits.diagnostic-addresses), as in a module header, a `use` declaration or an impl's header. -/
theorem partAt_none_iff {n : Node} {s : Span} : n.partAt s = none ↔ ∀ q, ¬n.Holds q s := by
  constructor
  · intro h q hq
    obtain ⟨p, hp, _⟩ := partAt_smallest hq
    rw [h] at hp
    cases hp
  · intro h
    cases hp : n.partAt s with
    | none => rfl
    | some p => exact absurd (partAt_holds hp) (h p)

/-- `use a;` then `impl T { fn f() {1} }`, with the function of the impl and its body. -/
private def file : Node := .group none [.text "use a;".toList,
  .group none [.text "impl T { ".toList,
    .group (some ([.name "main", .name "T", .name "f"], false)) [.text "fn f() ".toList,
      .group (some ([.name "main", .name "T", .name "f"], true)) [.text "{1}".toList]],
  .text " }".toList]]

/-- A span in the `use`, in the impl's header, in the signature, in the body, and over both. -/
example : file.partAt ⟨4, 1, by decide⟩ = none ∧ file.partAt ⟨6, 4, by decide⟩ = none ∧
    file.partAt ⟨18, 1, by decide⟩ = some [1, 1] ∧ file.partAt ⟨23, 1, by decide⟩ = some [1, 1, 1] ∧
    file.partAt ⟨20, 4, by decide⟩ = some [1, 1] := by decide

end Stilt.Recovery.Edits
