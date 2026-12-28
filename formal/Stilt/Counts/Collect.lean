import Stilt.Counts.Suspects
import Stilt.Counts.Walk

/-!
# The collection of cycles

The runtime frees cycles by trial deletion: from its candidates, it takes from each count the
references that the objects which the candidates lead to hold to one another. An object whose count
stays above zero is held from outside, so it and what it leads to are kept, and the others are
freed. `collected` is that, on whole sets: the runtime computes the same sets in place, with a
color for each object.

`Right.collected` proves that a collection keeps the counts right and leaves what stays as it was,
`Right.collected_unreached` that it frees only what the program doesn't reach, and
`Right.collected_all` that after it the program reaches everything that is there, when the
candidates miss nothing (`Suspected`). So every object is freed once nothing reaches it, those of
cycles included (cycles.freeing).

Left out: a collection doesn't look into a value that a `when` holds, and runs only while no other
thread runs the program's code. Here the value that a `when` holds is a root of its own.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap countIn)

/-- How many references to the object at `b` the objects of `S` hold. -/
def from' (h : Heap) (S : List Nat) (b : Nat) : Nat :=
  ((List.range h.length).map fun i => if i ∈ S then countIn (.ref b) (h.cell? i) else 0).sum

/-- What the candidates lead to: what a collection looks at. -/
def gray (h : Heap) (C : List Nat) : List Nat := reach h (C.map .ref)

/-- Whether something outside what a collection looks at holds the object at `a`: it is a constant,
or its count is more than the references that the collection found. -/
def outside (h : Heap) (C : List Nat) (a : Nat) : Bool :=
  match h.cell? a with
  | none => false
  | some c => c.rc = 0 || from' h (gray h C) a < c.rc

/-- What a collection keeps of what it looks at. -/
def black (h : Heap) (C : List Nat) : List Nat :=
  reach h (((gray h C).filter (outside h C)).map .ref)

/-- What a collection frees. -/
def white (h : Heap) (C : List Nat) : List Nat := (gray h C).filter fun a => a ∉ black h C

/-- The heap without the objects of `S`, whose references are taken from the counts. -/
def without (h : Heap) (S : List Nat) : Heap :=
  (List.range h.length).map fun i =>
    if i ∈ S then none else (h.cell? i).map fun c => { c with rc := c.rc - from' h S i }

/-- **The collection of cycles** from the candidates `C`. -/
def collected (h : Heap) (C : List Nat) : Heap := without h (white h C)

variable {h : Heap} {ws : List Word} {C S : List Nat} {a b : Nat}

/-! ## Sums over a part of the heap -/

theorem refs_range (h : Heap) (b : Nat) :
    h.refs b = ((List.range h.length).map fun i => countIn (.ref b) (h.cell? i)).sum := by
  unfold Heap.refs
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < h.length := by simpa using hi
  have : h.cell? i = h[i] := by simp [Heap.cell?, List.getElem?_eq_getElem hi']
  simp [this]

theorem sum_le {xs : List Nat} {f g : Nat → Nat} (hle : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hle x List.mem_cons_self
    have := ih fun y hy => hle y (List.mem_cons_of_mem _ hy)
    omega

theorem sum_add {xs : List Nat} {f g k : Nat → Nat} (he : ∀ x ∈ xs, f x + g x = k x) :
    (xs.map f).sum + (xs.map g).sum = (xs.map k).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := he x List.mem_cons_self
    have := ih fun y hy => he y (List.mem_cons_of_mem _ hy)
    omega

theorem sum_lt {xs : List Nat} {f g : Nat → Nat} (hle : ∀ x ∈ xs, f x ≤ g x) {a : Nat}
    (ha : a ∈ xs) (hlt : f a < g a) : (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h₁ := hle x List.mem_cons_self
    have h₂ := sum_le fun y hy => hle y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) ha
      omega

theorem from'_le (h : Heap) (S : List Nat) (b : Nat) : from' h S b ≤ h.refs b := by
  rw [refs_range]
  exact sum_le fun i _ => by split <;> omega

theorem from'_mono {T : List Nat} (hs : ∀ x ∈ S, x ∈ T) (b : Nat) : from' h S b ≤ from' h T b :=
  sum_le fun i _ => by
    by_cases hi : i ∈ S
    · simp [hi, hs i hi]
    · simp [hi]

/-- When the objects of `S` hold every reference to an object, each one that leads to it is of
`S`. -/
theorem mem_of_from' (he : from' h S b = h.refs b) (e : Edge h a b) : a ∈ S := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨c, hc, hm⟩ := e
  have : from' h S b < h.refs b := by
    rw [refs_range]
    refine sum_lt (a := a) (fun i _ => by split <;> omega)
      (List.mem_range.2 (Heap.cell?_lt hc)) ?_
    simp only [hn, ite_false, hc, countIn]
    exact List.count_pos_iff.2 hm
  omega

theorem without_cell? (h : Heap) (S : List Nat) (a : Nat) : (without h S).cell? a =
    if a ∈ S then none else (h.cell? a).map fun c => { c with rc := c.rc - from' h S a } := by
  by_cases hl : a < h.length
  · simp [without, Heap.cell?, List.getElem?_map, List.getElem?_range hl]
  · have hc : h.cell? a = none := by
      simp [Heap.cell?, List.getElem?_eq_none (Nat.le_of_not_lt hl)]
    have : (without h S)[a]? = none := List.getElem?_eq_none (by simpa [without] using hl)
    rw [hc]
    simp [Heap.cell?, this]

/-- The references that are left are those that the objects freed didn't hold. -/
theorem without_refs (h : Heap) (S : List Nat) (b : Nat) :
    (without h S).refs b + from' h S b = h.refs b := by
  rw [refs_range, refs_range h, show (without h S).length = h.length by simp [without]]
  refine sum_add fun i _ => ?_
  rw [without_cell?]
  split
  · simp [countIn]
  · cases h.cell? i <;> simp [countIn]

/-! ## A collection is right -/

/-- What a collection frees, nothing outside it holds: no word of the program, and no object that
the collection keeps or didn't look at. It is no constant. -/
theorem Right.white (r : Right h ws) (hw : b ∈ white h C) :
    .ref b ∉ ws ∧ ¬ Constant h b ∧ ∀ a, Edge h a b → a ∈ white h C := by
  obtain ⟨hg, hb⟩ := List.mem_filter.1 hw
  have hb : b ∉ black h C := by simpa using hb
  have hin : ∀ x, x ∈ gray h C → outside h C x = true → x ∈ black h C := fun x hx ho =>
    mem_reach.2 ⟨x, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, ho⟩, rfl⟩, .refl⟩
  have hout : outside h C b = false := by
    refine Bool.eq_false_iff.2 fun ho => hb (hin b hg ho)
  have key : ∀ c, h.cell? b = some c →
      c.rc ≠ 0 ∧ .ref b ∉ ws ∧ from' h (gray h C) b = h.refs b := by
    intro c hc
    simp only [outside, hc, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hout
    have := r.counts b c hc
    have hle := from'_le h (gray h C) b
    refine ⟨hout.1, fun hm => ?_, by omega⟩
    have := List.count_pos_iff.2 hm
    omega
  refine ⟨fun hm => ?_, fun ⟨c, hc, h0⟩ => (key c hc).1 h0, fun a e => ?_⟩
  · obtain ⟨c, hc⟩ := r.held b hm
    exact (key c hc).2.1 hm
  · obtain ⟨c, hc⟩ := r.items a b e
    refine List.mem_filter.2 ⟨mem_of_from' (key c hc).2.2 e, ?_⟩
    have : a ∉ black h C := fun ha => hb (by
      obtain ⟨x, hx, p⟩ := mem_reach.1 ha
      exact mem_reach.2 ⟨x, hx, p.tail e⟩)
    simpa using this

/-- **A collection frees only what the program doesn't reach** (cycles.freeing). -/
theorem Right.collected_unreached (r : Right h ws) (hw : a ∈ Counts.white h C) :
    ¬ Reached h ws a := by
  rintro ⟨x, hx, p⟩
  suffices ∀ y, Path h x y → y ∉ Counts.white h C from this a p hw
  intro y q
  induction q with
  | refl => exact fun hy => hx.elim (r.white hy).1 (r.white hy).2.1
  | tail _ e ih => exact fun hy => ih ((r.white hy).2.2 _ e)

/-- **A collection keeps the counts right**, and leaves alone what stays. -/
theorem Right.collected (r : Right h ws) (C : List Nat) :
    Right (Counts.collected h C) ws ∧ Shrinks h (Counts.collected h C) := by
  have hcell : ∀ a c', (Counts.collected h C).cell? a = some c' → a ∉ Counts.white h C ∧
      ∃ c, h.cell? a = some c ∧
        c' = { c with rc := c.rc - from' h (Counts.white h C) a } := by
    intro a c' hc'
    rw [Counts.collected, without_cell?] at hc'
    split at hc'
    · cases hc'
    · rename_i hn
      obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.1 hc'
      exact ⟨hn, c, hc, he.symm⟩
  have hlive : ∀ a, a ∉ Counts.white h C → Live h a → Live (Counts.collected h C) a :=
    fun a hn ⟨c, hc⟩ => ⟨_, by rw [Counts.collected, without_cell?, ite_eq_right hn, hc]; rfl⟩
  refine ⟨⟨fun a c' hc' => ?_, fun a b e => ?_, fun a hm => ?_⟩, fun a c' hc' => ?_,
    fun a c hc h0 => ?_⟩
  · obtain ⟨hn, c, hc, rfl⟩ := hcell a c' hc'
    have h₁ := r.counts a c hc
    have h₂ := without_refs h (Counts.white h C) a
    simp only [Counts.collected]
    omega
  · obtain ⟨c', hc', hm⟩ := e
    obtain ⟨hn, c, hc, rfl⟩ := hcell a c' hc'
    have e : Edge h a b := ⟨c, hc, hm⟩
    exact hlive b (fun hw => hn ((r.white hw).2.2 a e)) (r.items a b e)
  · exact hlive a (fun hw => (r.white hw).1 hm) (r.held a hm)
  · obtain ⟨_, c, hc, rfl⟩ := hcell a c' hc'
    exact ⟨c, hc, rfl⟩
  · have hn : a ∉ Counts.white h C := fun hw => (r.white hw).2.1 ⟨c, hc, h0⟩
    rw [Counts.collected, without_cell?, ite_eq_right hn, hc]
    simp only [Option.map_some, h0, Nat.zero_sub]
    rw [← h0]

/-- An object that a collection keeps has a reference that the collection doesn't take, so no count
falls to 0, which would make a constant of it. -/
theorem Right.collected_counted (r : Right h ws) {c : Cell} (hc : h.cell? a = some c)
    (h0 : c.rc ≠ 0) (hn : a ∉ Counts.white h C) : from' h (Counts.white h C) a < c.rc := by
  refine Classical.byContradiction fun hlt => ?_
  have hle := from'_le h (Counts.white h C) a
  have := r.counts a c hc
  have he : from' h (Counts.white h C) a = h.refs a := by omega
  obtain ⟨y, e⟩ := refs_pos.1 (show 0 < h.refs a by omega)
  have hy := List.mem_filter.1 (mem_of_from' he e)
  have hg : a ∈ gray h C := by
    obtain ⟨x, hx, p⟩ := mem_reach.1 hy.1
    exact mem_reach.2 ⟨x, hx, p.tail e⟩
  have hb : a ∈ black h C := Classical.byContradiction fun hb =>
    hn (List.mem_filter.2 ⟨hg, by simpa using hb⟩)
  obtain ⟨x, hx, p⟩ := mem_reach.1 hb
  cases p with
  | refl =>
    obtain ⟨z, hz, hez⟩ := List.mem_map.1 hx
    obtain rfl : z = a := by injection hez
    have ho := (List.mem_filter.1 hz).2
    simp only [outside, hc, Bool.or_eq_true, decide_eq_true_eq] at ho
    have := from'_mono (h := h) (S := Counts.white h C) (T := gray h C)
      (fun x hx => (List.mem_filter.1 hx).1) z
    omega
  | @tail d _ p e' =>
    have hd := (List.mem_filter.1 (mem_of_from' he e')).2
    have hdb : d ∉ black h C := by simpa using hd
    exact hdb (mem_reach.2 ⟨x, hx, p⟩)

/-- **After a collection, the program reaches everything that is there** (cycles.freeing), when an
object that nothing reached was one that a candidate led to. -/
theorem Right.collected_all (r : Right h ws) (s : Suspected h ws C)
    (hl : Live (Counts.collected h C) a) : Reached (Counts.collected h C) ws a := by
  obtain ⟨r', sh⟩ := r.collected C
  have hn : a ∉ Counts.white h C := fun hw => by
    obtain ⟨c, hc⟩ := hl
    rw [Counts.collected, without_cell?, ite_eq_left hw] at hc
    cases hc
  refine sh.reached r' (Classical.byContradiction fun hnr => ?_)
  -- What nothing reaches, the collection looks at.
  have looked : ∀ x, Live h x → ¬ Reached h ws x → x ∈ gray h C := fun x hx hnx => by
    obtain ⟨c, hc, p⟩ := (s x hx).resolve_left hnx
    exact mem_reach.2 ⟨c, List.mem_map.2 ⟨c, hc, rfl⟩, p⟩
  have hb : a ∈ black h C := Classical.byContradiction fun hb =>
    hn (List.mem_filter.2 ⟨looked a (sh.live hl) hnr, by simpa using hb⟩)
  obtain ⟨x, hx, p⟩ := mem_reach.1 hb
  obtain ⟨y, hy, he⟩ := List.mem_map.1 hx
  obtain rfl : y = x := by injection he
  obtain ⟨_, ho⟩ := List.mem_filter.1 hy
  have hny : ¬ Reached h ws y := fun hr => hnr (hr.path p)
  -- So nothing holds an object that it kept from outside.
  cases hc : h.cell? y with
  | none => simp [outside, hc] at ho
  | some c =>
    simp only [outside, hc, Bool.or_eq_true, decide_eq_true_eq] at ho
    rcases ho with h0 | hlt
    · exact hny (.root (.inr ⟨c, hc, h0⟩))
    · have hw : (ws.count (.ref y)) = 0 := List.count_eq_zero.2 fun hm => hny (.root (.inl hm))
      have := r.counts y c hc
      have hall : from' h (gray h C) y = h.refs y := by
        rw [refs_range]
        unfold from'
        congr 1
        refine List.map_congr_left fun i _ => ?_
        split
        · rfl
        · rename_i hi
          refine (Nat.eq_zero_of_not_pos fun hp => hi ?_).symm
          cases hci : h.cell? i with
          | none => simp [hci, countIn] at hp
          | some d =>
            rw [hci] at hp
            have e : Edge h i y := ⟨d, hci, List.count_pos_iff.1 hp⟩
            exact looked i e.live fun hr => hny (hr.path e.path)
      omega

/-- **A program that ends has freed all that it made**: when it holds nothing any more, a
collection leaves only constants, and what they lead to (cycles.freeing and
cycles.check-at-exit). -/
theorem Right.collected_ended (r : Right h []) (s : Suspected h [] C)
    (hno : ∀ a, ¬ Constant h a) : ∀ a, ¬ Live (Counts.collected h C) a := fun a hl => by
  obtain ⟨x, hx | ⟨c, hc, h0⟩, _⟩ := r.collected_all s hl
  · cases hx
  · rw [Counts.collected, without_cell?] at hc
    split at hc
    · cases hc
    · rename_i hn
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hc
      have := r.collected_counted hd (fun hz => hno x ⟨d, hd, hz⟩) hn
      simp only at h0
      omega

end Counts

end Stilt
