import Stilt.Format.Decls
import Stilt.Format.Keeps.Rows

/-!
# What the walk of declarations, types and patterns keeps
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-- A layout of a row that is good and has the row's ink. -/
structure Keeps (f : Form) (ks : List Kid) : Prop where
  good : Good f
  ink : f.doc.ink = inkOf ks

theorem keeps_doc {d : Doc} {ks : List Kid} (h : d.ink = inkOf ks) : Keeps ⟨d, {}⟩ ks :=
  ⟨good_doc d, h⟩

theorem keeps_row (ks : List Kid) : Keeps (row ks : Doc) ks := keeps_doc (ink_row ks)

theorem tiedPart_append (ks : List Kid) : ks = (tiedPart ks).1 ++ (tiedPart ks).2 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    unfold tiedPart
    split
    · rfl
    · simpa using ih

theorem ink_bareBounds {ks : List Kid} (h : Rows ks) : inkOf (bareBounds ks) = inkOf ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [rows_cons] at h
    have ih := ih h.2
    unfold bareBounds at ih ⊢
    rw [List.map_cons, inkOf_cons, ih, inkOf_cons]
    congr 1
    cases k with
    | node n f =>
      simp only [Kid.ink_node]
      cases hb : f.shape.bare with
      | none => rfl
      | some d => exact (h.1 : Good f).bare d hb
    | _ => rfl

theorem ink_signature {ks : List Kid} (h : Rows ks) : (signature ks).ink = inkOf ks := by
  unfold signature
  split
  · simp
  · rename_i s hs
    obtain ⟨t, t', rfl⟩ := split?_eq hs
    have ha := tiedPart_append s.after
    simp only [rows_append, rows_cons] at h
    have haf := h.2.2.2.2
    rw [ha, rows_append] at haf
    simp only
    split
    · rename_i f rest hr
      rw [hr] at ha
      conv => rhs; rw [ha]
      simp [ink_bareBounds haf.1]
    · conv => rhs; rw [ha]
      simp

theorem ink_functionType (ks : List Kid) : (functionType ks).ink = inkOf ks := by
  unfold functionType
  split
  · simp
  · rename_i s hs
    obtain ⟨t, t', rfl⟩ := split?_eq hs
    simp

/-- A row, each of whose parts is written on its own. -/
theorem ink_each {g : Kid → Doc} {ks : List Kid} (h : ∀ k ∈ ks, (g k).ink = k.ink) :
    (Doc.all (ks.map g)).ink = inkOf ks := by
  rw [Doc.ink_all, List.flatMap_map, inkOf]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h k (.head _), ih fun k hk => h k (.tail _ hk)]

theorem ink_one (k : Kid) : (row [k]).ink = k.ink := by simp

theorem ink_limits (ks : List Kid) : (limits ks).ink = inkOf ks :=
  ink_each fun k _ => by split <;> simp

theorem ink_documented {rest : List Kid → Doc} {ks : List Kid} (h : Rows ks)
    (hr : ∀ ls, Rows ls → (rest ls).ink = inkOf ls) : (documented rest ks).ink = inkOf ks := by
  fun_induction documented rest ks with
  | case1 w ks ih => rw [rows_cons] at h; simp [ih h.2]
  | case2 ks _ => exact hr ks h

theorem ink_file (ks : List Kid) : (file ks).ink = inkOf ks := by
  unfold file
  simp only
  generalize hp : List.takeWhile _ (List.takeWhile _ ks) = path
  have hk : ks = path ++ ks.drop path.length := by
    have : path <+: ks := hp ▸ (List.takeWhile_prefix _).trans (List.takeWhile_prefix _)
    obtain ⟨r, rfl⟩ := this
    simp
  have all : ((if path.isEmpty then [] else [Doc.element ++ row path])
      ++ (forms (ks.drop path.length)).map fun f => Doc.element ++ f.doc).flatMap Doc.ink
        = inkOf ks := by
    conv => rhs; rw [hk]
    rw [List.flatMap_append, List.flatMap_map, inkOf_append, ← ink_forms (ks.drop path.length)]
    congr 1
    split
    · rename_i he; rw [List.isEmpty_iff.1 he]; rfl
    · simp
  split
  · rename_i he; rw [he] at all; simpa using all
  · rename_i d ds he
    rw [he] at all
    simpa [List.flatMap_map] using all

theorem ink_item {ks : List Kid} (h : Rows ks) : (item ks).ink = inkOf ks := by
  unfold item
  split
  · exact ink_withMembers ks
  · split
    · exact ink_documented h fun _ => ink_signature
    · exact ink_documented h fun _ _ => ink_row _

theorem flatMap_mapIdx {α β γ : Type} {f : Nat → α → β} {g : β → List γ} {g' : α → List γ} :
    ∀ {as : List α}, (∀ i, ∀ a ∈ as, g (f i a) = g' a) → (as.mapIdx f).flatMap g = as.flatMap g'
  | [], _ => rfl
  | a :: as, h => by
    rw [List.mapIdx_cons, List.flatMap_cons, List.flatMap_cons, h 0 a (.head _)]
    rw [flatMap_mapIdx (f := fun i => f (i + 1)) fun i b hb => h (i + 1) b (.tail _ hb)]

theorem ink_recordFields (o c : Word) (inner : List Kid) :
    (recordFields o inner c).ink = o.ink ++ (inkOf inner ++ c.ink) := by
  simp only [recordFields, Doc.ink_group, Doc.ink_append, Word.ink_as, Doc.ink_all, Doc.ink_gap,
    List.append_nil, List.append_assoc]
  rw [flatMap_mapIdx (g' := elementInk), ink_elements]
  rintro i ⟨e, w⟩ _
  simp only [Doc.ink_append, Doc.ink_gap, Doc.ink_element, Doc.ink_flat, ink_row, elementInk,
    List.nil_append]
  congr 1
  cases w <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
    <;> split <;> simp

theorem ink_variants (ks : List Kid) : (variants ks).ink = inkOf ks := by
  simp only [variants, Doc.ink_group, Doc.ink_all]
  rw [flatMap_mapIdx (g' := Kid.ink)]
  · rfl
  · intro i k _
    split <;> simp

theorem ink_typeDecl (ks : List Kid) : (typeDecl ks).ink = inkOf ks := by
  unfold typeDecl
  simp only
  generalize hf : ks.takeWhile _ = front
  have hk : ks = front ++ ((ks.drop front.length).take 1 ++ (ks.drop front.length).tail) := by
    have : front <+: ks := hf ▸ List.takeWhile_prefix _
    obtain ⟨r, rfl⟩ := this
    cases r <;> simp
  split
  · rename_i o rest ht
    split
    · rename_i o' inner c he
      obtain ⟨t, t', he⟩ := ends?_eq he
      rw [ht, he] at hk
      conv => rhs; rw [hk]
      simp [ink_recordFields]
    · simp
  · split
    · simp
    · conv => rhs; rw [hk]
      simp [ink_variants]

theorem ink_oneList (o c : Punct) (st : Style) (ks : List Kid) :
    (oneList o c st ks).ink = inkOf ks := by
  unfold oneList
  split
  · rename_i s hs
    obtain ⟨t, t', rfl⟩ := split?_eq hs
    simp
  · simp

theorem keeps_whereClause (ks : List Kid) : Keeps (whereClause ks) ks := by
  refine ⟨⟨by simp [whereClause], by simp [whereClause], ?_, by simp [whereClause],
    by simp [whereClause], by simp [whereClause]⟩, ink_row ks⟩
  rintro d hd
  simp only [whereClause, Option.some.injEq] at hd ⊢
  subst hd
  simp only [ink_row]
  split
  · rename_i w rest hr
    split
    · rename_i hw
      obtain rfl : ks = rest.reverse ++ [.leaf (.punct .comma) w] := by
        rw [← List.reverse_reverse ks, hr]; simp
      simp [Word.ink_mayGo hw]
    · rfl
  · rfl

theorem ink_traitMember {ks : List Kid} (h : Rows ks) : (traitMember ks).ink = inkOf ks := by
  unfold traitMember
  split
  · exact ink_signature h
  · simp

theorem ink_macroUse (ks : List Kid) : (macroUse ks).ink = inkOf ks := by
  refine ink_each fun k _ => ?_
  split
  · simp [Token.ink, Word.ink]
  · rename_i n f
    simp only [Kid.ink_node]
    split
    · rename_i p hp; rw [hp]; simp [Token.ink]
    · rfl
  · simp

theorem ink_asWritten (ks : List Kid) : (asWritten ks).ink = inkOf ks := by
  unfold asWritten
  split
  · simp [Token.ink, Word.ink]
  · simp

theorem ink_type (ks : List Kid) : (type ks).ink = inkOf ks := by
  unfold type
  split
  · exact ink_oneList ..
  · split
    · exact ink_macroUse ks
    · exact ink_rowAs ..

theorem keeps_one {n : Name} {f : Form} (h : Rows [.node n f]) : Keeps f [.node n f] :=
  ⟨h _ (.head _), by simp⟩

theorem keeps_pattern {ks : List Kid} (h : Rows ks) : Keeps (pattern ks) ks := by
  unfold pattern
  split
  · exact keeps_one h
  · exact keeps_doc (ink_each fun k _ => by split <;> simp)

@[simp] theorem ink_minus (w : Word) : (minus w).ink = w.ink := by simp [minus]

theorem keeps_alt {ks : List Kid} (h : Rows ks) : Keeps (alt ks) ks := by
  unfold alt
  split
  · rename_i w
    refine ⟨by constructor <;> simp, by simp⟩
  · exact keeps_doc (by simp)
  · exact keeps_doc (ink_oneList ..)
  · exact keeps_doc (ink_oneList ..)
  · split
    · exact keeps_doc (ink_macroUse ks)
    · split <;> exact keeps_doc (ink_oneList ..)

/-- **A field keeps its name and its value**, which isn't repeated when it is a variable with the
field's name (syntax.format.punning). -/
theorem edited_punned {ks : List Kid} (h : Rows ks) :
    Good (punned ks) ∧ Edited (inkOf ks) (punned ks).doc.ink := by
  have plain : Good (row ks : Doc) ∧ Edited (inkOf ks) (row ks).ink :=
    ⟨good_doc _, .of_eq (ink_row ks).symm⟩
  unfold punned
  split
  · rename_i f c n v
    split
    · rename_i w hw
      split
      · rename_i hc
        obtain ⟨ht, hct, hcc, hwc⟩ := hc
        simp only [rows_cons] at h
        have hv : v.doc.ink = w.ink := (h.2.2.1 : Good v).name w hw
        refine ⟨good_doc _, ?_⟩
        have hwi : w.ink = Format.ink f.text := by
          rw [Word.ink, Trivia.ink_none (by simpa using hwc), ht]; rfl
        have hci : c.ink = [[':']] := by
          rw [Word.ink, Trivia.ink_none (by simpa using hcc), hct]; rfl
        simp only [inkOf_cons, Kid.ink_leaf, Kid.ink_node, hv, hwi, hci, inkOf_nil, List.append_nil,
          Word.ink_as]
        rw [show f.ink = f.trivia.ink ++ Format.ink f.text from rfl, List.append_assoc]
        exact .append (.refl _) (.pun _)
      · exact plain
    · exact plain
  · exact plain

end Stilt.Format
