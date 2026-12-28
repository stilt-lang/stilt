import Stilt.Names.Copies
import Stilt.Programs.BodySize
import Stilt.Programs.Results

/-!
# Which bodies are duplicates

W0302 is for a body that is the same as one before it. `Stilt.Names.Copies` says when two bodies
are the same, and `Stilt.Programs.BodySize` what the size of one counts. This module says which
bodies of a program are compared (docs.bodies-compared), and what a whole program reports:
`warned_iff` gives each warning from the bodies and their places alone. So the report depends
neither on the order in which an implementation finds the files, nor on how it groups the bodies,
as the compiler does by a hash.
-/

namespace Stilt.Programs.Duplicates

open Stilt.Lexical
open Stilt.Names.Copies (reports reports_iff)
open Stilt.Names.Tests (Before Before.irrefl Before.trans sorted_strictly)

/-- What a body is the body of. A function is one with a block, a method included, and a hole is a
function whose body is `= ?`. -/
inductive Kind where
  | function | hole | procedural | test | constant | «example» | property
  deriving DecidableEq, Repr

/-- A body: where its declaration's name is in the file, what it is, its tokens, whether phase 1 or
2 finds an error in it, and its typed body, with its parameters and locals numbered
(docs.same-body). -/
structure Body (α : Type) where
  place : Nat
  kind : Kind
  tokens : List Tok
  faulty : Bool
  typed : α
  deriving DecidableEq

/-- A module: its file, whether it is one of the program's own, and its bodies, in the order in
which an implementation finds them. A module of the standard library or of a fetched package isn't
one of the program's own. -/
structure Module (α : Type) where
  path : String
  own : Bool
  bodies : List (Body α)

/-- A body with its file and its place in it. -/
abbrev Located (α : Type) := (String × Nat) × Body α

variable {α : Type}

/-- The bodies compared are blocks of functions and methods, in the program's own modules, in which
phase 1 and phase 2 find no error (docs.bodies-compared), of 20 tokens or more (docs.body-size). -/
def Compared (p : List (Module α)) (x : Located α) : Prop :=
  ∃ m ∈ p, m.own ∧ ∃ b ∈ m.bodies, x = ((m.path, b.place), b) ∧
    b.kind = .function ∧ b.faulty = false ∧ fewest ≤ size b.tokens

/-! ## The report -/

/-- The order of places, as a test. -/
def upTo (x y : String × Nat) : Bool := decide (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2)

/-- Whether a body of one of the program's own modules is compared. -/
def comparedBody (b : Body α) : Bool :=
  b.kind = .function && !b.faulty && decide (fewest ≤ size b.tokens)

/-- The bodies compared, by their files' paths and then by their places. -/
def compared (p : List (Module α)) : List (Located α) :=
  ((p.filter (·.own)).flatMap fun m =>
    (m.bodies.filter comparedBody).map fun b => ((m.path, b.place), b)).mergeSort
      fun x y => upTo x.1 y.1

/-- What W0302 reports: each later body, with the first that is the same. -/
def warnings [DecidableEq α] (p : List (Module α)) : List (Located α × Located α) :=
  reports (fun x y => x.2.typed == y.2.typed) [] (compared p)

/-- No two files have one path, and no two bodies of a file one place. -/
def Apart (p : List (Module α)) : Prop :=
  (p.map (·.path)).Nodup ∧ ∀ m ∈ p, (m.bodies.map (·.place)).Nodup

theorem mem_compared {p : List (Module α)} {x : Located α} : x ∈ compared p ↔ Compared p x := by
  simp only [compared, comparedBody, List.mem_mergeSort, List.mem_flatMap, List.mem_filter,
    List.mem_map, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Compared, and_assoc]
  constructor
  · rintro ⟨m, hm, ho, b, hb, hk, hf, hs, rfl⟩
    exact ⟨m, hm, ho, b, hb, rfl, hk, hf, hs⟩
  · rintro ⟨m, hm, ho, b, hb, rfl, hk, hf, hs⟩
    exact ⟨m, hm, ho, b, hb, hk, hf, hs, rfl⟩

theorem upTo_total (x y : String × Nat) : (upTo x y || upTo y x) = true := by
  simp only [upTo, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : x.1 < y.1
  · exact .inl (.inl h)
  by_cases h' : y.1 < x.1
  · exact .inr (.inl h')
  have he : x.1 = y.1 := String.le_antisymm (String.not_lt.1 h') (String.not_lt.1 h)
  exact (Nat.le_total x.2 y.2).imp (fun k => .inr ⟨he, k⟩) fun k => .inr ⟨he.symm, k⟩

theorem upTo_trans (x y z : String × Nat) (h : upTo x y = true) (h' : upTo y z = true) :
    upTo x z = true := by
  simp only [upTo, decide_eq_true_eq] at *
  rcases h with h | ⟨h, k⟩ <;> rcases h' with h' | ⟨h', k'⟩
  · exact .inl (String.lt_trans h h')
  · exact .inl (h' ▸ h)
  · exact .inl (h ▸ h')
  · exact .inr ⟨h.trans h', Nat.le_trans k k'⟩

theorem upTo_strict (x y : String × Nat) (h : upTo x y = true) (hn : x ≠ y) : Before x y := by
  simp only [upTo, decide_eq_true_eq] at h
  refine h.imp id fun ⟨h, k⟩ => ⟨h, Nat.lt_of_le_of_ne k fun e => hn (Prod.ext h e)⟩

theorem compared_ordered {p : List (Module α)} (h : Apart p) :
    (compared p).Pairwise fun x y => Before x.1 y.1 := by
  refine sorted_strictly upTo_total upTo_trans upTo_strict ?_
  rw [List.map_flatMap]
  refine List.pairwise_flatMap.2 ⟨fun m hm => ?_, ?_⟩
  · rw [List.map_map]
    have hn := ((List.filter_sublist (p := comparedBody) (l := m.bodies)).map (·.place)).nodup
      (h.2 m (List.mem_filter.1 hm).1)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn
    rw [List.pairwise_map]
    exact hn.imp fun hne he => hne (congrArg Prod.snd he)
  · have hp := ((List.filter_sublist (l := p) (p := (·.own))).map (·.path)).nodup h.1
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hp
    refine hp.imp fun hne x hx y hy he => hne ?_
    simp only [List.map_map, List.mem_map, Function.comp] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact congrArg Prod.fst he

/-- In a list in order, what comes before one of its members is in the part before it. -/
theorem mem_front {u v : List (Located α)} {b c : Located α}
    (hl : (u ++ b :: v).Pairwise fun x y => Before x.1 y.1) (hc : c ∈ u ++ b :: v)
    (hb : Before c.1 b.1) : c ∈ u := by
  rcases List.mem_append.1 hc with h | h
  · exact h
  · rcases List.mem_cons.1 h with rfl | h
    · exact absurd hb (Before.irrefl _)
    · exact absurd (Before.trans hb
        ((List.pairwise_cons.1 (List.pairwise_append.1 hl).2.1).1 c h)) (Before.irrefl _)

/-- In a list in order, the first that passes a test before `b` is the least that does. -/
theorem first_before {l : List (Located α)} (hl : l.Pairwise fun x y => Before x.1 y.1)
    {t : Located α → Bool} {a b : Located α} :
    (∃ u v, l = u ++ b :: v ∧ u.find? t = some a) ↔
      b ∈ l ∧ a ∈ l ∧ t a ∧ Before a.1 b.1 ∧ ∀ c ∈ l, t c → ¬Before c.1 a.1 := by
  constructor
  · rintro ⟨u, v, rfl, hf⟩
    obtain ⟨ht, w, z, rfl, hn⟩ := List.find?_eq_some_iff_append.1 hf
    simp only [List.append_assoc, List.cons_append] at hl ⊢
    have h₁ := (List.pairwise_append.1 hl).2.1
    refine ⟨by simp, by simp, ht, (List.pairwise_cons.1 h₁).1 b (by simp), fun c hc htc hb => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · simpa [htc] using hn c hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact Before.irrefl _ hb
      · exact Before.irrefl _ (Before.trans hb ((List.pairwise_cons.1 h₁).1 c hc))
  · rintro ⟨hb, ha, ht, hab, hmin⟩
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hb
    refine ⟨u, v, rfl, ?_⟩
    obtain ⟨w, z, rfl⟩ := List.append_of_mem (mem_front hl ha hab)
    refine List.find?_eq_some_iff_append.2 ⟨ht, w, z, rfl, fun c hc => ?_⟩
    have := hmin c (by simp [hc])
    cases htc : t c with
    | false => rfl
    | true =>
      have hw := (List.pairwise_append.1 (List.pairwise_append.1 hl).1).2.2
      exact absurd (hw c hc a List.mem_cons_self) (this htc)

/-- **What a program reports.** A body is W0302, naming another, when both are compared
(docs.bodies-compared) and the same, and the other is the first of the program that is: by the paths
of the files and then by the places in them (docs.duplicate-bodies). -/
theorem warned_iff [DecidableEq α] {p : List (Module α)} (h : Apart p) {b a : Located α} :
    (b, a) ∈ warnings p ↔ Compared p b ∧ Compared p a ∧ a.2.typed = b.2.typed ∧
      Before a.1 b.1 ∧ ∀ c, Compared p c → c.2.typed = b.2.typed → ¬Before c.1 a.1 := by
  rw [warnings, reports_iff, first_before (compared_ordered h)]
  simp only [mem_compared, beq_iff_eq, eq_comm (a := b.2.typed)]

/-- So each compared body but the first of those that are the same has one warning, and the first
has none: three copies give two (docs.duplicate-bodies). -/
theorem warned_once [DecidableEq α] {p : List (Module α)} (h : Apart p) {b : Located α}
    (hb : Compared p b) :
    ((∃ a, (b, a) ∈ warnings p) ↔ ∃ c, Compared p c ∧ c.2.typed = b.2.typed ∧ Before c.1 b.1) ∧
      ∀ a a', (b, a) ∈ warnings p → (b, a') ∈ warnings p → a = a' := by
  refine ⟨⟨fun ⟨a, ha⟩ => ?_, fun ⟨c, hc, hs, hl⟩ => ?_⟩, fun a a' ha ha' => ?_⟩
  · obtain ⟨-, hc, hs, hl, -⟩ := (warned_iff h).1 ha
    exact ⟨a, hc, hs, hl⟩
  · obtain ⟨u, v, he⟩ := List.append_of_mem (mem_compared.2 hb)
    have ho := compared_ordered h
    rw [he] at ho
    have hu : c ∈ u := mem_front ho (he ▸ mem_compared.2 hc) hl
    cases hf : u.find? fun y => b.2.typed == y.2.typed with
    | none => simpa [hs] using List.find?_eq_none.1 hf c hu
    | some a => exact ⟨a, reports_iff _ |>.2 ⟨u, v, he, hf⟩⟩
  · obtain ⟨-, hc, hs, -, hm⟩ := (warned_iff h).1 ha
    obtain ⟨-, hc', hs', -, hm'⟩ := (warned_iff h).1 ha'
    obtain ⟨u, v, he⟩ := List.append_of_mem (mem_compared.2 hc)
    have ho := List.pairwise_append.1 (he ▸ compared_ordered h)
    rcases List.mem_append.1 (he ▸ mem_compared.2 hc') with hx | hx
    · exact absurd (ho.2.2 _ hx _ List.mem_cons_self) (hm a' hc' hs')
    · rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact absurd ((List.pairwise_cons.1 ho.2.1).1 _ hx) (hm' a hc hs)

/-! ## An example -/

/-- A body of `n` tokens. -/
def sample (place : Nat) (kind : Kind) (faulty : Bool) (n typed : Nat) : Body Nat :=
  ⟨place, kind, List.replicate n (.lower "x".toList), faulty, typed⟩

/-- Three copies of the body `7` give two warnings, which name the one of the file `a.lt`, though
the program's files are found in another order. A copy in a dependency, in a test and in a body
with an error is none, and neither is a body of 19 tokens (docs.bodies-compared). -/
example : (warnings [⟨"b.lt", true, [sample 9 .function false 20 7, sample 4 .function false 20 7]⟩,
      ⟨"a.lt", true, [sample 5 .function false 20 7, sample 1 .function true 20 7,
        sample 2 .test false 20 7, sample 3 .function false 19 8, sample 8 .function false 19 8]⟩,
      ⟨"_dep.lt", false, [sample 1 .function false 20 7]⟩]).map (fun w => (w.1.1, w.2.1)) =
    [(("b.lt", 4), ("a.lt", 5)), (("b.lt", 9), ("a.lt", 5))] := by decide_cbv

end Stilt.Programs.Duplicates
