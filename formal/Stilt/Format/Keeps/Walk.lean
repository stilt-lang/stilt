import Stilt.Format.Keeps.Postfix
import Stilt.Format.Keeps.Macros
import Stilt.Format.Walk

/-!
# What the walk of a tree keeps

`edited_layOut` says that the canonical text of a tree holds what each of its words says, but for
the edits of `Edited`.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-! ## The walk -/

theorem Keeps.edited {f : Form} {ks : List Kid} (h : Keeps f ks) :
    Good f ∧ Edited (inkOf ks) f.doc.ink := ⟨h.good, .of_eq h.ink.symm⟩

/-- Each production keeps the ink of its row. -/
theorem edited_form (n : Name) {ks : List Kid} (h : Rows ks) :
    Good (form n ks) ∧ Edited (inkOf ks) (form n ks).doc.ink := by
  have doc : ∀ {d : Doc}, d.ink = inkOf ks → Good ⟨d, {}⟩ ∧ Edited (inkOf ks) d.ink :=
    fun h => (keeps_doc h).edited
  unfold form
  split
  all_goals first
    | exact doc (ink_item h) | exact doc (ink_limits ks) | exact doc (ink_signature h)
    | exact doc (ink_withMembers ks) | exact doc (ink_documented h fun _ => ink_traitMember)
    | exact doc (ink_documented h fun _ => ink_signature)
    | exact doc (ink_documented h fun _ _ => ink_row _) | exact doc (ink_typeDecl ks)
    | exact doc (ink_oneList ..) | exact (keeps_whereClause ks).edited
    | exact doc (ink_syntaxForm h) | exact (keeps_bits (ink_armBits h)).edited
    | exact (keeps_bits (ink_matcherBits h)).edited | exact doc (ink_asWritten ks)
    | exact doc (ink_type ks) | exact doc (ink_functionType ks) | exact doc (ink_tightRow ks)
    | exact (keeps_pattern h).edited | exact (keeps_alt h).edited | exact edited_punned h
    | exact edited_block h | exact (keeps_stmt h).edited | exact doc (ink_splice ks)
    | exact (keeps_ifForm h).edited | exact (keeps_catchArm h).edited | exact doc (ink_rowAs ..)
    | exact (keeps_fallback h).edited | exact (keeps_level h).edited | exact (keeps_unary h).edited
    | exact (keeps_postfix h).edited | exact doc (ink_row ks)

/-- The ink of a tree's words. -/
def treeInk : Forest Term Name Word → List Text
  | .nil => []
  | .leaf t w r => (if t = .sep ∨ t = .endOfFile then [] else w.ink) ++ treeInk r
  | .node _ k r => treeInk k ++ treeInk r

theorem edited_walk (f : Forest Term Name Word) :
    Rows (walk f) ∧ Edited (treeInk f) (inkOf (walk f)) := by
  fun_induction walk f with
  | case1 => exact ⟨rows_nil, .refl _⟩
  | case2 w r ih => exact ⟨rows_cons.2 ⟨trivial, ih.1⟩, by simpa [treeInk] using ih.2⟩
  | case3 w r ih => simpa [treeInk] using ih
  | case4 t w r h h' ih =>
    refine ⟨rows_cons.2 ⟨trivial, ih.1⟩, ?_⟩
    simp only [treeInk, inkOf_cons, Kid.ink_leaf]
    rw [ite_eq_right (by rintro (rfl | rfl) <;> simp_all)]
    exact .append (.refl _) ih.2
  | case5 n k r ihk ihr =>
    have := edited_form n ihk.1
    exact ⟨rows_cons.2 ⟨this.1, ihr.1⟩, .append (ihk.2.trans this.2) ihr.2⟩

/-- Laying out a tree keeps its words and what stands after them. -/
theorem edited_layOut (f : Forest Term Name Word) (last : Trivia) :
    ∃ ws, Edited (treeInk f ++ last.ink) ws ∧ Woven ws (layOut f last) := by
  have hr := render_woven (last := last) (is := ((file (walk f)).items {}).1) (after := none)
    (s := {})
  rw [← List.flatMap_map (f := Item.token) (g := Token.ink), Doc.items_tokens,
    show (file (walk f)).tokens.flatMap Token.ink = inkOf (walk f) from ink_file _] at hr
  exact ⟨_, .append (edited_walk f).2 (.refl _), hr⟩

end Stilt.Format
