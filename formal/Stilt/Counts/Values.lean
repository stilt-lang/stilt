import Stilt.Counts.Collect

/-!
# The values that objects stand for

What a program means by its words: a number, a **node** with the values that it holds, which a
list, a record, a tuple, a variant and a closure all are, or the handle of a `Shared<T>`, whose
value is in a store. A node is a value of its own, however many words lead to its object. A handle
is one of the store's places, so every copy of it reaches one value (values.shared).

`Sound m σ ps` ties the memory `m` to the store `σ` and to what the program holds: `ps` pairs each
word that it holds with the value that the word stands for. The counts are right, the candidates
miss nothing, and each object stands for a finite value, which a path through a handle leaves. So
every cycle goes through a handle (`Sound.cycle`, cycles.through-shared-values).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap)

/-- A value. -/
inductive Val where
  | num (n : Int64)
  | node (vs : List Val)
  | handle (k : Nat)

instance : Inhabited Val := ⟨.num 0⟩

/-- A word that the program holds, with the value that it stands for. -/
abbrev Pair := Word × Val

/-- The words of `ps`. -/
abbrev words (ps : List Pair) : List Word := ps.map (·.1)

/-- The values of `ps`. -/
abbrev vals (ps : List Pair) : List Val := ps.map (·.2)

/-- The memory of a run: its heap, the address of each handle's object, in the order they were
made, and the candidates of the next collection. -/
structure Mem where
  heap : Heap
  handles : List Nat
  cands : List Nat

/-- The word stands for the value, in a heap whose handles are at `H`. -/
inductive Stands (h : Heap) (H : List Nat) : Word → Val → Prop
  | num (n : Int64) : Stands h H (.num n) (.num n)
  | node {a : Nat} {c : Cell} {vs : List Val} (ha : a ∉ H) (hc : h.cell? a = some c)
      (hlen : c.items.length = vs.length)
      (hall : ∀ i, i < vs.length → Stands h H (c.items.getD i default) (vs.getD i default)) :
      Stands h H (.ref a) (.node vs)
  | handle {a k : Nat} (hk : H[k]? = some a) (hl : Live h a) : Stands h H (.ref a) (.handle k)

variable {h h' : Heap} {H H' : List Nat} {w : Word} {v : Val} {a b : Nat}

/-- A word stands for what it did when the nodes hold what they did and the handles are there. -/
theorem Stands.mono (s : Stands h H w v) (hH : ∀ (k : Nat) a, H[k]? = some a → H'[k]? = some a)
    (hnew : ∀ a ∈ H', a ∈ H ∨ ¬ Live h a)
    (hcell : ∀ a c, a ∉ H → h.cell? a = some c → ∃ c', h'.cell? a = some c' ∧ c'.items = c.items)
    (hlive : ∀ a ∈ H, Live h a → Live h' a) : Stands h' H' w v := by
  induction s with
  | num n => exact .num n
  | node ha hc hlen _ ih =>
    obtain ⟨c', hc', hi⟩ := hcell _ _ ha hc
    exact .node (fun hm => (hnew _ hm).elim ha fun hn => hn ⟨_, hc⟩) hc' (hi ▸ hlen)
      fun i hi' => hi ▸ ih i hi'
  | handle hk hl => exact .handle (hH _ _ hk) (hlive _ (List.mem_of_getElem? hk) hl)

theorem getD_mem {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

/-- A word whose object a step keeps stands for what it did. -/
theorem Stands.shrinks {ws : List Word} (s : Stands h H w v) (sh : Shrinks h h')
    (r : Right h' ws) (hw : ∀ a, w = .ref a → Live h' a) : Stands h' H w v := by
  induction s with
  | num n => exact .num n
  | @node a c vs ha hc hlen _ ih =>
    obtain ⟨c', hc'⟩ := hw a rfl
    obtain ⟨d, hd, he⟩ := sh.back a c' hc'
    rw [hc] at hd; cases hd
    refine .node ha hc' (he ▸ hlen) fun i hi => he ▸ ih i hi fun b hb => ?_
    exact r.items a b ⟨c', hc', he ▸ hb ▸ getD_mem (by omega)⟩
  | handle hk _ => exact .handle hk (hw _ rfl)

/-- An object that no other leads to may change: every word but its own stands for what it did. -/
theorem Stands.elsewhere (s : Stands h H w v) (h0 : h.refs a = 0) (hw : w ≠ .ref a)
    (hh : ∀ b, b ≠ a → h'.cell? b = h.cell? b) : Stands h' H w v := by
  induction s with
  | num n => exact .num n
  | @node b c vs hb hc hlen _ ih =>
    refine .node hb ((hh b fun he => hw (he ▸ rfl)).trans hc) hlen fun i hi => ih i hi fun he => ?_
    have := refs_pos.2 ⟨b, c, hc, he ▸ getD_mem (d := default) (by omega : i < c.items.length)⟩
    omega
  | @handle b k hk hl =>
    refine .handle hk ?_
    obtain ⟨c, hc⟩ := hl
    exact ⟨c, (hh b fun he => hw (he ▸ rfl)).trans hc⟩

theorem Stands.live (s : Stands h H (.ref a) v) : Live h a := by
  cases s with
  | node _ hc => exact ⟨_, hc⟩
  | handle _ hl => exact hl

/-- The memory `m` is right for a program that holds the words of `ps`, which stand for their
values, with the store `σ`. -/
structure Sound (m : Mem) (σ : List Val) (ps : List Pair) : Prop where
  right : Right m.heap (words ps)
  suspected : Suspected m.heap (words ps) m.cands
  counted : ∀ a, ¬ Constant m.heap a
  stands : ∀ p ∈ ps, Stands m.heap m.handles p.1 p.2
  nodup : m.handles.Nodup
  made : ∀ a ∈ m.handles, a < m.heap.length
  size : m.handles.length = σ.length
  shared : ∀ k a c, m.handles[k]? = some a → m.heap.cell? a = some c →
    ∃ w, c.items = [w] ∧ Stands m.heap m.handles w (σ.getD k default)
  nodes : ∀ a, Live m.heap a → ∃ v, Stands m.heap m.handles (.ref a) v

variable {m : Mem} {σ : List Val} {ps qs : List Pair}

theorem mem_words {p : Pair} (hp : p ∈ ps) : p.1 ∈ words ps := List.mem_map.2 ⟨p, hp, rfl⟩

/-- Only how many times the program holds each object matters. -/
theorem Sound.of_count (s : Sound m σ ps) (hs : ∀ p ∈ qs, Stands m.heap m.handles p.1 p.2)
    (hc : ∀ b, (words qs).count (.ref b) = (words ps).count (.ref b)) : Sound m σ qs where
  right := s.right.of_count hc
  suspected a hl := (s.suspected a hl).imp (fun ⟨r, hr, p⟩ => ⟨r, hr.imp (fun hm =>
    List.count_pos_iff.1 (hc r ▸ List.count_pos_iff.2 hm)) id, p⟩) id
  counted := s.counted
  stands := hs
  nodup := s.nodup
  made := s.made
  size := s.size
  shared := s.shared
  nodes := s.nodes

theorem Sound.perm (s : Sound m σ ps) (hp : ps.Perm qs) : Sound m σ qs :=
  s.of_count (fun p hm => s.stands p (hp.mem_iff.2 hm)) fun _ => ((hp.map _).count_eq _).symm

/-! ## Cycles -/

/-- An object on a cycle leads to a handle on it: what a word stands for is finite, and only a
handle is where it stops. -/
theorem Stands.cycle (s : Stands h H w v) : ∀ a, w = .ref a → Chain h a a →
    ∃ b ∈ H, Path h a b ∧ Path h b a := by
  induction s with
  | num n => exact fun a he => nomatch he
  | handle hk _ => intro a he _; cases he; exact ⟨_, List.mem_of_getElem? hk, .refl, .refl⟩
  | @node a c vs ha hc hlen _ ih =>
    intro x he hch
    cases he
    -- The cycle begins with a reference to something that the node holds.
    obtain ⟨y, e, p⟩ : ∃ y, Edge h a y ∧ Path h y a := by
      obtain ⟨z, p, e⟩ := hch
      rcases p.head with rfl | ⟨y, e', q⟩
      · exact ⟨_, e, .refl⟩
      · exact ⟨y, e', q.tail e⟩
    have hy := (edge_iff hc).1 e
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hy
    have hget' : c.items.getD i default = .ref y := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hget]; rfl
    obtain ⟨b, hb, q, q'⟩ := ih i (by omega) y hget' ⟨a, p, e⟩
    exact ⟨b, hb, e.path.trans q, q'.trans p⟩

/-- **A value reaches itself only through a handle** (cycles.through-shared-values): every cycle of
the heap goes through one. -/
theorem Sound.cycle (s : Sound m σ ps) (hc : Chain m.heap a a) :
    ∃ b ∈ m.handles, Path m.heap a b ∧ Path m.heap b a := by
  obtain ⟨x, p, e⟩ := hc
  have hl : Live m.heap a := by
    rcases p.head with rfl | ⟨_, e', _⟩
    · exact e.live
    · exact e'.live
  obtain ⟨v, hv⟩ := s.nodes a hl
  exact hv.cycle a rfl ⟨x, p, e⟩

/-- A mark on each handle and on what a marked object holds, as the runtime puts, is enough for a
collection to look at marked objects alone (`Suspected.letGo_unmarked`). -/
theorem Sound.marks {M : Nat → Prop} (s : Sound m σ ps) (hM : ∀ a ∈ m.handles, M a)
    (hc : ∀ x y, M x → Edge m.heap x y → M y) : Marks m.heap M where
  closed := hc
  cycles _ hx := by
    obtain ⟨b, hb, _, p⟩ := s.cycle hx
    exact ⟨b, hM b hb, p⟩

end Counts

end Stilt
