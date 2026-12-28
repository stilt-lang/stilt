import Stilt.Counts.Reach
import Stilt.Builds.Release

/-!
# Counts that are right, of any graph

`Right h ws` ties the counts of a heap to what holds each object: the count of an object that is no
constant is the number of references to it, those that objects hold and those of the program's words
`ws`, and no reference leads to an object that was freed. It asks nothing of the values that the
words stand for, so it holds of heaps with cycles.

A release keeps it (`Right.release`), so a release frees an object only when nothing that the
program holds reaches it (`Right.release_reached`), and never frees one twice
(`Right.release_once`).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap letGo release_cons release_nil)

/-- The counts are the references, and every reference leads to an object that isn't freed. -/
structure Right (h : Heap) (ws : List Word) : Prop where
  counts : ∀ a c, h.cell? a = some c → c.rc = 0 ∨ c.rc = h.refs a + ws.count (.ref a)
  items : ∀ a b, Edge h a b → Live h b
  held : ∀ a, .ref a ∈ ws → Live h a

/-- A step that frees objects or changes their counts: it leaves alone what the others hold, and
the constants. -/
structure Shrinks (h h' : Heap) : Prop where
  back : ∀ a c', h'.cell? a = some c' → ∃ c, h.cell? a = some c ∧ c'.items = c.items
  constant : ∀ a c, h.cell? a = some c → c.rc = 0 → h'.cell? a = some c

variable {h h' : Heap} {ws : List Word} {a b : Nat}

theorem Shrinks.refl (h : Heap) : Shrinks h h := ⟨fun _ c hc => ⟨c, hc, rfl⟩, fun _ _ hc _ => hc⟩

theorem Shrinks.trans {h₁ h₂ h₃ : Heap} (s : Shrinks h₁ h₂) (t : Shrinks h₂ h₃) :
    Shrinks h₁ h₃ where
  back a c₃ h₃ := by
    obtain ⟨c₂, h₂, e₂⟩ := t.back a c₃ h₃
    obtain ⟨c₁, h₁, e₁⟩ := s.back a c₂ h₂
    exact ⟨c₁, h₁, e₂.trans e₁⟩
  constant a c hc h0 := t.constant a c (s.constant a c hc h0) h0

theorem Shrinks.edge (s : Shrinks h h') : Edge h' a b → Edge h a b := fun ⟨c', hc', hm⟩ => by
  obtain ⟨c, hc, he⟩ := s.back a c' hc'
  exact ⟨c, hc, he ▸ hm⟩

theorem Shrinks.live (s : Shrinks h h') : Live h' a → Live h a := fun ⟨c', hc'⟩ => by
  obtain ⟨c, hc, _⟩ := s.back a c' hc'
  exact ⟨c, hc⟩

theorem Shrinks.path (s : Shrinks h h') (p : Path h' a b) : Path h a b := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (s.edge e)

/-- An object that stays leads to what it led to. -/
theorem Shrinks.edge_of_live (s : Shrinks h h') (e : Edge h a b) (hl : Live h' a) :
    Edge h' a b := by
  obtain ⟨c, hc, hm⟩ := e
  obtain ⟨c', hc'⟩ := hl
  obtain ⟨d, hd, he⟩ := s.back a c' hc'
  rw [hc] at hd; cases hd
  exact ⟨c', hc', he ▸ hm⟩

theorem Right.perm {ws' : List Word} (r : Right h ws) (hp : ws.Perm ws') : Right h ws' where
  counts a c hc := by rw [← hp.count_eq]; exact r.counts a c hc
  items := r.items
  held a hm := r.held a (hp.mem_iff.2 hm)

/-- Only how many times the program holds each object matters. -/
theorem Right.of_count {ws' : List Word} (r : Right h ws)
    (hc : ∀ a, ws'.count (.ref a) = ws.count (.ref a)) : Right h ws' where
  counts a c hcell := by rw [hc]; exact r.counts a c hcell
  items := r.items
  held a hm := r.held a (List.count_pos_iff.1 (hc a ▸ List.count_pos_iff.2 hm))

/-- A number is held by nothing. -/
theorem Right.num_iff {n : Int64} : Right h (.num n :: ws) ↔ Right h ws :=
  ⟨fun r => r.of_count fun a => by simp, fun r => r.of_count fun a => by simp⟩

/-- An object of count 1 that the program holds: no object leads to it, and the program holds no
other reference to it. -/
theorem Right.sole {c : Cell} (r : Right h (.ref a :: ws)) (hc : h.cell? a = some c)
    (h1 : c.rc = 1) : h.refs a = 0 ∧ .ref a ∉ ws := by
  have := r.counts a c hc
  rw [List.count_cons_self] at this
  exact ⟨by omega, fun hm => by have := List.count_pos_iff.2 hm; omega⟩

/-- What is reached is still there. -/
theorem Right.live (r : Right h ws) : Reached h ws a → Live h a
  | ⟨x, hx, p⟩ => by
    induction p with
    | refl =>
      rcases hx with hm | ⟨c, hc, _⟩
      · exact r.held _ hm
      · exact ⟨c, hc⟩
    | tail _ e _ => exact r.items _ _ e

/-- The counts are right again once the object at `a` is replaced or freed, when the references
that it gains or loses are those that the program loses or gains. -/
theorem Right.write {vs : List Word} {c : Cell} {o : Option Cell} (r : Right h ws)
    (hc : h.cell? a = some c)
    (hb : ∀ b, b ≠ a → Builds.countIn (.ref b) o + vs.count (.ref b) =
      c.items.count (.ref b) + ws.count (.ref b))
    (ha : ∀ d, o = some d → d.rc = 0 ∨ d.rc = (h.write a o).refs a + vs.count (.ref a))
    (hn : o = none → (h.write a o).refs a = 0 ∧ .ref a ∉ vs) : Right (h.write a o) vs := by
  have stays : ∀ b, b ≠ a → Live h b → Live (h.write a o) b := fun b hne ⟨d, hd⟩ =>
    ⟨d, (Heap.cell?_write_ne hne o).trans hd⟩
  have here : o ≠ none → Live (h.write a o) a := fun ho => by
    obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    exact ⟨d, Heap.cell?_write_same hc _⟩
  -- An object that something holds after the write was held before, so it was there.
  have was : ∀ b, b ≠ a → 0 < (h.write a o).refs b + vs.count (.ref b) → Live h b := by
    intro b hne hp
    have h₁ := Heap.refs_write hc o b
    have h₂ := hb b hne
    by_cases hr : 0 < h.refs b
    · obtain ⟨x, e⟩ := refs_pos.1 hr
      exact r.items x b e
    · exact r.held b (List.count_pos_iff.1 (by omega))
  refine ⟨fun b d hd => ?_, fun x b e => ?_, fun b hm => ?_⟩
  · by_cases he : b = a
    · subst he
      rw [Heap.cell?_write_same hc] at hd
      exact ha d hd
    · rw [Heap.cell?_write_ne he] at hd
      have := Heap.refs_write hc o b
      have := hb b he
      have := r.counts b d hd
      omega
  · have hp := refs_pos.2 ⟨x, e⟩
    by_cases he : b = a
    · subst he
      exact here fun ho => by have := (hn ho).1; omega
    · exact stays b he (was b he (by omega))
  · by_cases he : b = a
    · subst he
      exact here fun ho => (hn ho).2 hm
    · exact stays b he (was b he (by have := List.count_pos_iff.2 hm; omega))

theorem letGo_constant {c : Cell} (hc : h.cell? a = some c) (h0 : c.rc = 0) :
    letGo h (.ref a) = (h, []) := by simp [Builds.letGo, hc, h0]

theorem letGo_last {c : Cell} (hc : h.cell? a = some c) (h1 : c.rc = 1) :
    letGo h (.ref a) = (h.write a none, c.items) := by simp [Builds.letGo, hc, h1]

theorem letGo_more {c : Cell} (hc : h.cell? a = some c) (h2 : 1 < c.rc) :
    letGo h (.ref a) = (h.write a (some { c with rc := c.rc - 1 }), []) := by
  have h0 : c.rc ≠ 0 := by omega
  have h1 : c.rc ≠ 1 := by omega
  simp [Builds.letGo, hc, h0, h1]

/-- A release makes no constant. -/
theorem letGo_counted {w : Word} (hno : ∀ a, ¬ Constant h a) (b : Nat) :
    ¬ Constant (letGo h w).1 b := by
  rintro ⟨d, hd, h0⟩
  cases w with
  | num n => exact hno b ⟨d, hd, h0⟩
  | ref a =>
    cases hc : h.cell? a with
    | none => simp only [Builds.letGo, hc] at hd; exact hno b ⟨d, hd, h0⟩
    | some c =>
      have hkinds : c.rc = 0 ∨ c.rc = 1 ∨ 1 < c.rc := by omega
      rcases hkinds with hz | h1 | h2
      · exact hno a ⟨c, hc, hz⟩
      · rw [letGo_last hc h1] at hd
        by_cases he : b = a
        · subst he; rw [Heap.cell?_write_same hc] at hd; cases hd
        · rw [Heap.cell?_write_ne he] at hd; exact hno b ⟨d, hd, h0⟩
      · rw [letGo_more hc h2] at hd
        by_cases he : b = a
        · subst he; rw [Heap.cell?_write_same hc] at hd; cases hd; simp only at h0; omega
        · rw [Heap.cell?_write_ne he] at hd; exact hno b ⟨d, hd, h0⟩

/-- **One reference less keeps the counts right**, once the references of the object that this
frees are counted as the program's. -/
theorem Right.letGo {w : Word} (r : Right h (w :: ws)) :
    Right (letGo h w).1 ((letGo h w).2 ++ ws) ∧ Shrinks h (letGo h w).1 := by
  cases w with
  | num n => exact ⟨Right.num_iff.1 r, .refl h⟩
  | ref a =>
    obtain ⟨c, hc⟩ := r.held a List.mem_cons_self
    simp only [Builds.letGo, hc]
    by_cases h0 : c.rc = 0
    · simp only [h0, ite_true]
      refine ⟨⟨fun b d hd => ?_, r.items, fun b hm => r.held b (List.mem_cons_of_mem _ hm)⟩,
        .refl h⟩
      by_cases he : a = b
      · subst he; rw [hc] at hd; cases hd; exact .inl h0
      · simpa [List.count_cons, he] using r.counts b d hd
    by_cases h1 : c.rc = 1
    · rw [ite_eq_right h0, ite_eq_left h1]
      obtain ⟨hr, hw⟩ := r.sole hc h1
      have hi : .ref a ∉ c.items := fun hm => by
        have := List.count_pos_iff.2 hm
        have := Heap.count_le_refs hc a
        omega
      refine ⟨r.write hc (fun b hb => ?_) (by simp) fun _ => ⟨?_, by simp [hi, hw]⟩,
        fun b d hd => ?_, fun b d hd hz => ?_⟩
      · simp [Builds.countIn, Ne.symm hb]
      · have := Heap.refs_write hc none a
        simp only [Builds.countIn] at this
        omega
      · by_cases he : b = a
        · subst he; rw [Heap.cell?_write_same hc] at hd; cases hd
        · rw [Heap.cell?_write_ne he] at hd; exact ⟨d, hd, rfl⟩
      · rw [Heap.cell?_write_ne fun he => ?_]
        · exact hd
        · subst he; rw [hc] at hd; cases hd; exact h0 hz
    · rw [ite_eq_right h0, ite_eq_right h1]
      have hcount := r.counts a c hc
      rw [List.count_cons_self] at hcount
      refine ⟨r.write hc (fun b hb => ?_) (fun d hd => ?_) (by simp), fun b d hd => ?_,
        fun b d hd hz => ?_⟩
      · simp [Builds.countIn, Ne.symm hb]
      · cases hd
        have := Heap.refs_write hc (some { c with rc := c.rc - 1 }) a
        simp only [Builds.countIn] at this
        simp only [List.nil_append]
        omega
      · by_cases he : b = a
        · subst he
          rw [Heap.cell?_write_same hc] at hd; cases hd
          exact ⟨c, hc, rfl⟩
        · rw [Heap.cell?_write_ne he] at hd; exact ⟨d, hd, rfl⟩
      · rw [Heap.cell?_write_ne fun he => ?_]
        · exact hd
        · subst he; rw [hc] at hd; cases hd; exact h0 hz

/-- **A release keeps the counts right**, and leaves alone what the objects that stay hold. -/
theorem Right.release {rs : List Word} (r : Right h (rs ++ ws)) :
    Right (Builds.release h rs) ws ∧ Shrinks h (Builds.release h rs) := by
  induction hn : rs.length + h.size using Nat.strongRecOn generalizing h rs with
  | ind n ih =>
    cases rs with
    | nil => rw [release_nil]; exact ⟨r, .refl h⟩
    | cons w rs =>
      obtain ⟨r', s⟩ := Right.letGo (ws := rs ++ ws) r
      have hs := Builds.letGo_size h w
      obtain ⟨r'', s'⟩ := ih _ (by subst hn; simp; omega) (h := (Builds.letGo h w).1)
        (rs := (Builds.letGo h w).2 ++ rs)
        (by rwa [List.append_assoc]) rfl
      rw [release_cons]
      exact ⟨r'', s.trans s'⟩

/-- What the program reaches stays reached when a step frees objects and keeps the counts right. -/
theorem Shrinks.reached (s : Shrinks h h') (r : Right h' ws) :
    Reached h ws a → Reached h' ws a := by
  rintro ⟨x, hx, p⟩
  have hx' : Root h' ws x := hx.imp id fun ⟨c, hc, h0⟩ => ⟨c, s.constant x c hc h0, h0⟩
  induction p with
  | refl => exact .root hx'
  | tail _ e ih => exact ih.path (s.edge_of_live e (r.live ih)).path

/-- **A release frees nothing that the program still reaches** (cycles.freeing): each object that
a path leads to from what the program holds is there after it, and holds what it held. -/
theorem Right.release_reached {rs : List Word} {c : Cell} (r : Right h (rs ++ ws))
    (hr : Reached h ws a) (hc : h.cell? a = some c) :
    ∃ c', (Builds.release h rs).cell? a = some c' ∧ c'.items = c.items := by
  obtain ⟨r', s⟩ := r.release
  obtain ⟨c', hc'⟩ := r'.live (s.reached r' hr)
  obtain ⟨d, hd, he⟩ := s.back a c' hc'
  rw [hc] at hd; cases hd
  exact ⟨c', hc', he⟩

/-! ## More references, and new objects -/

/-- **An object of count 1 that the program holds is reached from nothing else that it holds**, so
a change to it shows nowhere else. -/
theorem Right.alone {c : Cell} (r : Right h (.ref a :: ws)) (hc : h.cell? a = some c)
    (h1 : c.rc = 1) : ∀ b, .ref b ∈ ws → ¬ Path h b a := by
  obtain ⟨hr, hw⟩ := r.sole hc h1
  rintro b hb p
  cases p with
  | refl => exact hw hb
  | tail _ e => have := refs_pos.2 ⟨_, e⟩; omega

/-- One reference more to an object that is there keeps the counts right. -/
theorem Right.dup {w : Word} (r : Right h ws) (hw : ∀ a, w = .ref a → Live h a) :
    Right (Builds.dup h w) (w :: ws) := by
  cases w with
  | num n => exact Right.num_iff.2 r
  | ref a =>
    obtain ⟨c, hc⟩ := hw a rfl
    by_cases h0 : c.rc = 0
    · have he : Builds.dup h (.ref a) = h := by simp [Builds.dup, hc, h0]
      rw [he]
      refine ⟨fun b d hd => ?_, r.items, fun b hm => ?_⟩
      · by_cases hab : a = b
        · subst hab; rw [hc] at hd; cases hd; exact .inl h0
        · simpa [List.count_cons, hab] using r.counts b d hd
      · rcases List.mem_cons.1 hm with he | hm
        · injection he with he; exact he ▸ ⟨c, hc⟩
        · exact r.held b hm
    · have he : Builds.dup h (.ref a) = h.write a (some { c with rc := c.rc + 1 }) := by
        simp [Builds.dup, hc, h0]
      rw [he]
      refine r.write hc (fun b hb => by simp [Builds.countIn, Ne.symm hb]) (fun d hd => ?_)
        (by simp)
      cases hd
      have := r.counts a c hc
      have := Heap.refs_write hc (some { c with rc := c.rc + 1 }) a
      simp only [Builds.countIn] at this
      simp only [List.count_cons_self]
      omega

/-- What a new object, at the end of the heap, changes. -/
theorem cell?_new (h : Heap) (c : Cell) (a : Nat) :
    (h ++ [some c]).cell? a = if a = h.length then some c else h.cell? a := by
  by_cases ha : a < h.length
  · rw [Heap.cell?_append_lt _ ha, ite_eq_right (by omega)]
  · by_cases he : a = h.length
    · subst he; rw [Heap.cell?_append_new, ite_eq_left rfl]
    · rw [ite_eq_right he]
      simp [Heap.cell?, List.getElem?_eq_none (l := h) (i := a) (by omega),
        List.getElem?_eq_none (l := h ++ [some c]) (i := a) (by simp; omega)]

/-- **A new object takes the references that it is made of**, and the program holds the one to
it. -/
theorem Right.alloc {is : List Word} (r : Right h (is ++ ws)) :
    Right (h ++ [some ⟨1, is⟩]) (.ref h.length :: ws) := by
  have old : ∀ b, Live h b → Live (h ++ [some ⟨1, is⟩]) b := fun b hl => by
    obtain ⟨c, hc⟩ := hl
    exact ⟨c, by rw [cell?_new, ite_eq_right (by have := Heap.cell?_lt hc; omega)]; exact hc⟩
  have fresh : ∀ b, Live h b → b ≠ h.length := fun b hl he => by have := hl.lt; omega
  have none₀ : h.refs h.length = 0 := Nat.eq_zero_of_not_pos fun hp => by
    obtain ⟨x, e⟩ := refs_pos.1 hp
    exact fresh _ (r.items _ _ e) rfl
  have hin : ∀ w ∈ is ++ ws, w ≠ .ref h.length := fun w hm he =>
    fresh _ (r.held _ (he ▸ hm)) rfl
  refine ⟨fun a c hc => ?_, fun a b e => ?_, fun a hm => ?_⟩
  · rw [Heap.refs_append]
    rw [cell?_new] at hc
    split at hc
    · rename_i he
      subst he; cases hc
      have h₁ : is.count (.ref h.length) = 0 :=
        List.count_eq_zero.2 fun hm => hin _ (List.mem_append_left _ hm) rfl
      have h₂ : ws.count (.ref h.length) = 0 :=
        List.count_eq_zero.2 fun hm => hin _ (List.mem_append_right _ hm) rfl
      simp [Builds.countIn, none₀, h₁, h₂]
    · rename_i he
      have := r.counts a c hc
      rw [List.count_append] at this
      simp only [Builds.countIn, List.count_cons, beq_iff_eq, Word.ref.injEq, Ne.symm he,
        ite_false, Nat.add_zero]
      omega
  · obtain ⟨c, hc, hm⟩ := e
    rw [cell?_new] at hc
    split at hc
    · cases hc; exact old b (r.held b (List.mem_append_left _ hm))
    · exact old b (r.items a b ⟨c, hc, hm⟩)
  · rcases List.mem_cons.1 hm with he | hm
    · injection he with he
      exact ⟨⟨1, is⟩, by rw [cell?_new, ite_eq_left he]⟩
    · exact old a (r.held a (List.mem_append_right _ hm))

/-! ## No object is freed twice -/

/-- A release that stops at a reference to an object that was freed: `none`. An address is never
given to another object here, so a second freeing of an object would be such a reference. -/
def strictN : Nat → Heap → List Word → Option Heap
  | 0, h, _ => some h
  | _ + 1, h, [] => some h
  | n + 1, h, .num _ :: ws => strictN n h ws
  | n + 1, h, .ref a :: ws =>
    if (h.cell? a).isNone then none
    else strictN n (letGo h (.ref a)).1 ((letGo h (.ref a)).2 ++ ws)

/-- The strict release of the references `ws`. -/
def strict (h : Heap) (ws : List Word) : Option Heap := strictN (ws.length + h.size) h ws

/-- **A release meets no object that was freed**, so it frees none twice. -/
theorem Right.release_once {rs : List Word} (r : Right h (rs ++ ws)) :
    strict h rs = some (Builds.release h rs) := by
  suffices H : ∀ (n : Nat) (h : Heap) (rs : List Word), Right h (rs ++ ws) →
      rs.length + h.size ≤ n → strictN n h rs = some (Builds.release h rs) from
    H _ h rs r (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro h rs _ hn
    obtain rfl := List.length_eq_zero_iff.1 (show rs.length = 0 by omega)
    rw [release_nil]; rfl
  | succ n ih =>
    intro h rs r hn
    cases rs with
    | nil => rw [release_nil]; rfl
    | cons w rs =>
      have hs := Builds.letGo_size h w
      have hrec := ih (Builds.letGo h w).1 ((Builds.letGo h w).2 ++ rs)
        (by rw [List.append_assoc]; exact (Right.letGo (ws := rs ++ ws) r).1)
        (by simp at hn ⊢; omega)
      rw [release_cons]
      cases w with
      | num k => exact hrec
      | ref a =>
        obtain ⟨c, hc⟩ := r.held a List.mem_cons_self
        simp only [strictN, hc, Option.isNone_some, Bool.false_eq_true, ite_false]
        exact hrec

end Counts

end Stilt
