import Stilt.Format.Keeps.Exprs
import Stilt.Format.Postfix

/-!
# What the walk of first forms, fields, calls and indexes keeps
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-- A form made of the start of a row, and the rest of the row: they have the ink of the whole. -/
structure Begins (r : Form × List Kid) (ks : List Kid) : Prop where
  good : Good r.1
  rest : Rows r.2
  ink : r.1.doc.ink ++ inkOf r.2 = inkOf ks

theorem begins_doc {d : Doc} {ls ks : List Kid} (hr : Rows ls) (h : d.ink ++ inkOf ls = inkOf ks) :
    Begins (⟨d, {}⟩, ls) ks := ⟨good_doc d, hr, h⟩

theorem inkOf_take_drop (n : Nat) (ks : List Kid) :
    inkOf (ks.take n) ++ inkOf (ks.drop n) = inkOf ks := by
  rw [← inkOf_append, List.take_append_drop]

theorem inkOf_take_tail (ks : List Kid) : inkOf (ks.take 1) ++ inkOf ks.tail = inkOf ks := by
  cases ks <;> simp

theorem rows_take_drop {n : Nat} {ks : List Kid} (h : Rows ks) :
    Rows (ks.take n) ∧ Rows (ks.drop n) := by
  rw [← rows_append, List.take_append_drop]; exact h

/-- Where a form ends with the first part of a row that isn't `p`. -/
theorem begins_to {p : Kid → Bool} {f : List Kid → Doc} {ks front rest : List Kid} (h : Rows ks)
    (hs : ks.span p = (front, rest)) (hf : ∀ ls, Rows ls → (f ls).ink = inkOf ls) :
    Begins (⟨f (front ++ rest.take 1), {}⟩, rest.drop 1) ks := by
  obtain rfl := span_append hs
  rw [rows_append] at h
  refine begins_doc (rows_take_drop h.2).2 ?_
  rw [hf _ (rows_append.2 ⟨h.1, (rows_take_drop h.2).1⟩), inkOf_append, inkOf_append,
    List.append_assoc, inkOf_take_drop]

theorem begins_toBlock {f : List Kid → Doc} {ks : List Kid} (h : Rows ks)
    (hf : ∀ ls, Rows ls → (f ls).ink = inkOf ls) : Begins (toBlock f ks) ks := by
  unfold toBlock
  split
  rename_i hs
  exact begins_to h hs hf

theorem begins_toBrace {f : List Kid → Doc} {ks : List Kid} (h : Rows ks)
    (hf : ∀ ls, Rows ls → (f ls).ink = inkOf ls) : Begins (toBrace f ks) ks := by
  unfold toBrace
  split
  rename_i hs
  exact begins_to h hs hf

theorem begins_keyword {k : Keyword} {t : Term} {w : Word} {rest : List Kid}
    (h : Rows (.leaf t w :: rest)) :
    Begins (keywordForm k w (.leaf t w :: rest) rest) (.leaf t w :: rest) := by
  have hr := (rows_cons.1 h).2
  unfold keywordForm
  split
  · exact begins_toBrace h fun _ _ => ink_matchForm _
  · exact begins_toBrace h fun _ _ => ink_handlerForm _
  · exact begins_toBlock h fun _ _ => ink_headed _
  · exact begins_toBlock h fun _ _ => ink_headed _
  · exact begins_toBlock h fun _ _ => ink_row _
  · exact begins_toBlock h fun _ _ => ink_row _
  · exact begins_toBlock h fun _ _ => ink_row _
  · exact begins_toBlock h fun _ _ => ink_row _
  · split
    rename_i f after hf
    have hb : Begins (f, after) rest := by
      split at hf
      · exact hf ▸ begins_toBrace hr fun _ _ => ink_matchForm _
      · exact hf ▸ begins_toBlock hr fun _ _ => ink_headed _
      · cases hf
        exact begins_doc (rows_take_drop hr).2 (by rw [ink_row, inkOf_take_drop])
    exact begins_doc hb.rest (by simp [← hb.ink])
  · exact ⟨by constructor <;> simp, hr, by simp⟩
  · exact ⟨by constructor <;> simp, hr, by simp⟩
  · exact begins_doc hr (by simp)

theorem begins_bracketed {o c : Punct} {st : Style} {ks : List Kid} (h : Rows ks) :
    Begins (bracketed o c st ks) ks := by
  unfold bracketed
  split
  · rename_i s hs
    obtain ⟨t, t', rfl⟩ := split?_eq hs
    simp only [rows_append, rows_cons] at h
    exact begins_doc h.2.2.2.2 (by simp)
  · exact begins_doc rows_nil (by simp)

theorem pathOf_append (ks : List Kid) : (pathOf ks).1 ++ (pathOf ks).2 = ks := by
  fun_induction pathOf ks <;> simp_all

theorem begins_named {t : Term} {w : Word} {rest : List Kid} (h : Rows (.leaf t w :: rest)) :
    Begins (named w (.leaf t w :: rest) rest) (.leaf t w :: rest) := by
  have hr := (rows_cons.1 h).2
  have hp := pathOf_append (.leaf t w :: rest)
  unfold named
  split
  rename_i path after hs
  rw [hs] at hp
  simp only at hp
  split
  · exact begins_bracketed h
  · rename_i ls
    rw [← hp] at h ⊢
    simp only [rows_append, rows_cons] at h
    exact begins_doc h.2.2.2.2 (by simp [ink_macroUse])
  · rename_i ls _
    rw [← hp] at h ⊢
    simp only [rows_append, rows_cons] at h
    exact begins_doc h.2.2.2 (by simp [ink_macroUse])
  · exact ⟨by constructor <;> simp, hr, by simp⟩

theorem begins_primary {ks : List Kid} (h : Rows ks) : Begins (primary ks) ks := by
  unfold primary
  split
  · exact begins_doc rows_nil (by simp)
  · rename_i n f rest
    rw [rows_cons] at h
    exact ⟨h.1, h.2, by simp⟩
  · rw [rows_cons] at h
    exact begins_doc h.2 (by simp)
  · rename_i t w rest
    have hr := (rows_cons.1 h).2
    have one : Good ⟨w.as .word, { name := some w }⟩ := by constructor <;> simp
    split
    · exact begins_bracketed h
    · exact begins_bracketed h
    · exact begins_doc (rows_take_drop hr).2 (by simp [inkOf_take_tail])
    · exact ⟨by constructor <;> simp, hr, by simp⟩
    · exact ⟨by constructor <;> simp, hr, by simp⟩
    · exact ⟨by constructor <;> simp, hr, by simp⟩
    · unfold interpolated
      split
      rename_i hs
      have := begins_to (f := fun ls => .flat (row ls)) h hs fun ls _ => by simp
      exact ⟨by constructor <;> simp, this.rest, this.ink⟩
    · split
      · rename_i inner u c after hs
        have hk := span_append hs
        rw [hk] at hr ⊢
        simp only [rows_append, rows_cons] at hr
        exact begins_doc hr.2.2 (by simp)
      · exact begins_doc rows_nil (by simp)
    · exact begins_named h
    · exact begins_keyword h
    · exact begins_named h
    · exact begins_named h
    · exact begins_doc hr (by simp)

/-! ## Chains of calls -/

@[simp] theorem Link.doc_field (d : Doc) : (Link.field d).doc = d := rfl
@[simp] theorem Link.doc_call (d : Doc) (h : Option Nat) : (Link.call d h).doc = d := rfl
@[simp] theorem Link.doc_index (d : Doc) : (Link.index d).doc = d := rfl

theorem ink_links : ∀ (n : Nat) {ks : List Kid}, Rows ks →
    (links n ks).flatMap (·.doc.ink) = inkOf ks
  | 0, ks, _ => by simp [links]
  | n + 1, ks, h => by
    unfold links
    split
    · simp only [rows_cons] at h
      simp [ink_links n h.2.2]
    · split
      · rename_i s hs
        obtain ⟨t, t', he⟩ := split?_eq hs
        rw [he] at h ⊢
        simp only [rows_append, rows_cons] at h
        simp [ink_links n h.2.2.2.2]
      · simp
    · rename_i o rest
      split
      rename_i inner after hs
      have := span_append hs
      subst this
      simp only [rows_append, rows_cons] at h
      simp only [List.flatMap_cons, ink_links n (rows_take_drop h.2.2).2]
      simp [inkOf_take_tail]
    · rfl
    · simp

theorem keeps_postfix {ks : List Kid} (h : Rows ks) : Keeps (postfixForm ks) ks := by
  have hp := begins_primary h
  unfold postfixForm
  split
  rename_i f rest hs
  rw [hs] at hp
  have hl := ink_links (rest.length + 1) hp.rest
  simp only
  generalize links (rest.length + 1) rest = ls at hl
  split
  · rename_i he
    rw [List.isEmpty_iff.1 he] at hl
    exact ⟨hp.good, by rw [← hp.ink, ← hl]; simp⟩
  · split
    · exact keeps_doc (by rw [← hp.ink, ← hl]; simp [List.flatMap_map])
    · refine keeps_doc ?_
      simp only [Doc.ink_group, Doc.ink_all, List.flatMap_cons]
      rw [flatMap_mapIdx (g' := (·.doc.ink)), hl, hp.ink]
      intro i l _
      split
      · split <;> simp
      · rfl

end Stilt.Format
