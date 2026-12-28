import Stilt.Grammar.Viable

/-!
# Checking the words that finish each point

`ways` compares the words and the sets of `Grammar.Ways` with every point of every
production, so that the kernel can compute them.
-/

namespace Stilt.Grammar.Grammar

variable {T N : Type} [DecidableEq T] [DecidableEq N]

/-- The words of a name's points, in the order in which `points` lists them. -/
def wordAt (g : Grammar T N) (fuel : Nat) (words : N → List (List Nat)) (m : N) (p : Point T N) :
    List Nat :=
  match g.points fuel m with
  | none => []
  | some ps => ((ps.zip (words m)).lookup p).getD []

/-- Whether what `Ways` says holds at a point. `depth` is how deep the parser may recur to read the
point's word. -/
def wayAt (g : Grammar T N) (enders : N → Nat) (depth : Nat) (m : N)
    (word : Point T N → List Nat) (p : Point T N) : Bool :=
  let hs := p.heads
  (if p.nullable then (g.union hs &&& enders m) == 0
    else match g.run id depth p (word p) with
      | .done _ [] => true
      | _ => false)
  && hs.all fun s =>
    match s with
    | .term _ => true
    | .node n =>
      let q := p.next s
      if q.nullable then subset (enders m) (enders n)
      else match word q with
        | c :: _ => (enders n).testBit c
        | [] => false

def waysOf (g : Grammar T N) (fuel depth : Nat) (enders : N → Nat) (words : N → List (List Nat))
    (m : N) : Bool :=
  subset (g.first m) (g.union (Point.heads [g.rhs m]))
    && match g.points fuel m with
      | none => false
      | some ps =>
        let way := ps.zip (words m)
        ps.all (g.wayAt enders depth m fun p => (way.lookup p).getD [])

theorem lookup_mem {α β : Type} [BEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : ∃ k, (a == k) ∧ (k, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · cases h
      exact ⟨k, ‹_›, List.mem_cons_self⟩
    · obtain ⟨k', hk, hm⟩ := ih h
      exact ⟨k', hk, List.mem_cons_of_mem _ hm⟩

variable {g : Grammar T N} {fuel depth : Nat} {enders : N → Nat} {words : N → List (List Nat)}

/-- Every word that `wordAt` gives is empty or listed. -/
theorem mem_wordAt {m : N} {p : Point T N} {c : Nat} (h : c ∈ g.wordAt fuel words m p) :
    ∃ w ∈ words m, c ∈ w := by
  unfold wordAt at h
  split at h
  · cases h
  · rename_i ps _
    cases hl : (ps.zip (words m)).lookup p with
    | none => rw [hl] at h; cases h
    | some w =>
      rw [hl] at h
      obtain ⟨k, _, hk⟩ := lookup_mem hl
      exact ⟨w, (List.of_mem_zip hk).2, h⟩

theorem way_at (h : ∀ m, g.waysOf fuel depth enders words m) {m : N} {p : Point T N} (hp : g.Reach m p) :
    g.wayAt enders depth m (g.wordAt fuel words m) p := by
  have := h m
  simp only [waysOf, Bool.and_eq_true] at this
  have := this.2
  unfold wordAt
  split at this
  · cases this
  · rename_i ps hps
    exact List.all_eq_true.1 this p (mem_points hps hp)

theorem ways_of (hn : ∀ n, (g.rhs n).nullable = false)
    (h : ∀ m, g.waysOf fuel depth enders words m) : g.Ways enders (g.wordAt fuel words) where
  ends m p hp hq c hc s hs := by
    have := way_at h hp
    simp only [wayAt, hq, ite_true, Bool.and_eq_true, beq_iff_eq] at this
    have := congrArg (·.testBit c) this.1
    simp only [Nat.testBit_and, hc, Bool.and_true, Nat.zero_testBit] at this
    cases hb : (g.begins s).testBit c with
    | false => rfl
    | true => rw [testBit_union.2 ⟨s, hs, hb⟩] at this; cases this
  last m p hp n hs hq c hc := by
    have := way_at h hp
    simp only [wayAt, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.2 _ hs
    simp only [hq, ite_true] at this
    exact subset_iff.1 this c hc
  inside m p hp n hs hq := by
    have := way_at h hp
    simp only [wayAt, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.2 _ hs
    simp only [hq, Bool.false_eq_true, ite_false] at this
    split at this
    · rename_i c w hw
      exact ⟨c, w, hw, this⟩
    · cases this
  finish m p hp hq := by
    have := way_at h hp
    simp only [wayAt, hq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at this
    have := this.1
    split at this
    · rename_i f hr
      obtain ⟨hy, hc⟩ := run_sound hn hr
      exact ⟨f, hc, by simpa using hy.symm⟩
    · cases this
  start n c hc he := by
    have := h n
    simp only [waysOf, Bool.and_eq_true] at this
    obtain ⟨s, hs, hb⟩ := testBit_union.1 (subset_iff.1 this.1 c hc)
    rw [he s hs] at hb
    cases hb

end Stilt.Grammar.Grammar
