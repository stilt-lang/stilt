import Stilt.Format.Keeps.Decls
import Stilt.Format.Macros

/-!
# What the walk of a macro's declaration keeps
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

def bitsInk (bs : List Bit) : List Text := bs.flatMap Bit.ink

@[simp] theorem bitsInk_nil : bitsInk [] = [] := rfl
@[simp] theorem bitsInk_cons (b : Bit) (bs : List Bit) : bitsInk (b :: bs) = b.ink ++ bitsInk bs :=
  rfl
@[simp] theorem bitsInk_append (bs cs : List Bit) :
    bitsInk (bs ++ cs) = bitsInk bs ++ bitsInk cs := by simp [bitsInk]

theorem ink_inBlock (block : Bool) (bs : List Bit) : ∀ d,
    bitsInk (inBlock.go block d bs) = bitsInk bs := by
  intro d
  fun_induction inBlock.go block d bs <;> simp_all [Bit.ink]

theorem ink_arm (bs : List Bit) : ∀ (os : List Open) (l : Option Last),
    (arm os l bs).1.ink = bitsInk bs := by
  induction bs with
  | nil => exact fun _ _ => rfl
  | cons b bs ih =>
    intro os l
    cases b with
    | form d => simp [arm, ih, Bit.ink]
    | tok w r => simp [arm, ih, Bit.ink, Token.ink, Word.ink]
    | opens w b => cases b <;> simp [arm, ih, Bit.ink, Token.ink, Word.ink]
    | closes w b => cases b <;> simp [arm, ih, Bit.ink, Token.ink, Word.ink]
    | sep b =>
      simp only [arm, bitsInk_cons, Bit.ink, List.nil_append]
      split <;> cases b <;> simp [ih, Token.ink] <;> rfl

theorem ink_armLines (bss : List (List Bit)) :
    (armLines bss).flatMap Doc.ink = bss.flatMap bitsInk := by
  induction bss with
  | nil => rfl
  | cons bs bss ih =>
    simp only [armLines, List.flatMap_cons, ih, Doc.ink_append, ink_arm]
    split <;> simp [Token.ink] <;> rfl

theorem ink_bits {f : Form} (h : Good f) : bitsInk f.bits = f.doc.ink := by
  unfold Form.bits
  cases hb : f.shape.bits with
  | none => simp [Bit.ink]
  | some bs => exact h.bits bs hb

theorem ink_bitsOf {repeats : Bool} {ks : List Kid} (h : Rows ks) :
    bitsInk (bitsOf repeats ks) = inkOf ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [rows_cons] at h
    have ih := ih h.2
    unfold bitsOf at ih ⊢
    rw [List.flatMap_cons, bitsInk_append, ih, inkOf_cons]
    congr 1
    cases k with
    | node n f => exact ink_bits h.1
    | sep => rfl
    | leaf t w => simp [Bit.ink]

theorem ink_groupBits {ks : List Kid} (h : Rows ks) : bitsInk (groupBits ks) = inkOf ks := by
  unfold groupBits
  split
  · rename_i o inner c he
    obtain ⟨t, t', rfl⟩ := ends?_eq he
    simp only [rows_append, rows_cons] at h
    simp [inBlock, ink_inBlock, ink_bitsOf h.2.1, Bit.ink]
  · exact ink_bitsOf h

theorem ink_matcherBits {ks : List Kid} (h : Rows ks) : bitsInk (matcherBits ks) = inkOf ks := by
  unfold matcherBits
  split
  · generalize Kid.leaf _ _ :: _ = ls at h ⊢
    induction ls with
    | nil => rfl
    | cons k ls ih =>
      rw [rows_cons] at h
      rw [List.flatMap_cons, bitsInk_append, ih h.2, inkOf_cons]
      congr 1
      split
      · rfl
      · rw [ink_bitsOf (by simp [h.1])]; simp
  · split
    · exact ink_groupBits h
    · exact ink_bitsOf h
  · exact ink_bitsOf h

theorem ink_armBits {ks : List Kid} (h : Rows ks) : bitsInk (armBits ks) = inkOf ks := by
  unfold armBits
  split
  rename_i front rest hs
  obtain rfl := span_append hs
  rw [rows_append] at h
  have ht : Rows (rest.take 1) ∧ Rows (rest.drop 1) := by
    rw [← rows_append, List.take_append_drop]; exact h.2
  rw [bitsInk_append, ink_groupBits (rows_append.2 ⟨h.1, ht.1⟩), ink_bitsOf ht.2, inkOf_append,
    inkOf_append, List.append_assoc, ← inkOf_append (rest.take 1), List.take_append_drop]

theorem keeps_bits {ks : List Kid} {bs : List Bit} (h : bitsInk bs = inkOf ks) :
    Keeps ⟨row ks, { bits := some bs }⟩ ks := by
  refine ⟨⟨by simp, by simp, by simp, ?_, by simp, by simp⟩, ink_row ks⟩
  rintro _ hb
  cases hb
  exact h.trans (ink_row ks).symm

theorem ink_syntaxForm {ks : List Kid} (h : Rows ks) : (syntaxForm ks).ink = inkOf ks := by
  unfold syntaxForm
  split
  · rename_i s hs
    obtain ⟨t, t', rfl⟩ := split?_eq hs
    simp only [rows_append, rows_cons] at h
    have ha : (armLines ((forms s.inner).map (·.bits))).flatMap Doc.ink = inkOf s.inner := by
      rw [ink_armLines, List.flatMap_map, ← ink_forms]
      have hg := good_forms h.2.2.1
      generalize forms s.inner = fs at hg
      induction fs with
      | nil => rfl
      | cons f fs ih =>
        rw [List.flatMap_cons, List.flatMap_cons, ink_bits (hg f (.head _)),
          ih fun f hf => hg f (.tail _ hf)]
    simp only [Doc.ink_append, ink_row, Word.ink_as, Doc.ink_all, List.flatMap_map, Doc.ink_gap,
      Doc.ink_element, List.nil_append, ha, inkOf_append, inkOf_cons, Kid.ink_leaf]
    split <;> simp
  · simp

end Stilt.Format
