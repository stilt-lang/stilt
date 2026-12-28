import Stilt.Format.Exprs
import Stilt.Format.Keeps.Decls

/-!
# What the walk of statements and expressions keeps
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-! ## Blocks and statements -/

/-- **A block keeps its statements.** One that would go on with the statement before it gets
parentheses, and no other changes. -/
theorem edited_block {ks : List Kid} (h : Rows ks) :
    Good (block ks) ∧ Edited (inkOf ks) (block ks).doc.ink := by
  unfold block
  split
  · rename_i o inner c he
    obtain ⟨t, t', rfl⟩ := ends?_eq he
    simp only [rows_append, rows_cons] at h
    refine ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
    simp only [ink_braces, Word.ink_asBody, inkOf_cons, inkOf_append, Kid.ink_leaf, inkOf_nil,
      List.append_nil]
    refine .append (.refl _) (.append ?_ (.refl _))
    rw [← ink_forms]
    have hg := good_forms h.2.1
    generalize forms inner = fs at hg
    have : ∀ (fs : List Form) (g : Nat → Form → Doc), (∀ f ∈ fs, Good f) →
        (∀ i f, Good f → Edited f.doc.ink (g i f).ink) →
          Edited (fs.flatMap (·.doc.ink)) ((fs.mapIdx g).flatMap Doc.ink) := by
      intro fs
      induction fs with
      | nil => exact fun _ _ _ => .refl _
      | cons f fs ih =>
        intro g hf hg
        rw [List.mapIdx_cons, List.flatMap_cons, List.flatMap_cons]
        exact .append (hg 0 f (hf f (.head _)))
          (ih (fun i => g (i + 1)) (fun f h => hf f (.tail _ h)) fun i f h => hg (i + 1) f h)
    refine this fs _ hg fun i f hf => ?_
    split
    · exact .refl _
    · cases hw : f.shape.wrapped with
      | none => exact .refl _
      | some d => exact hf.wrapped d hw
  · exact ⟨good_doc _, .of_eq (ink_row ks).symm⟩

/-- A `Doc` that has nothing before its first token to give has no token. -/
theorem bared_none {d : Doc} (h : (bared d).2 = none) : (bared d).1.ink = [] ∧ d.ink = [] := by
  induction d with
  | tok t => simp [bared] at h
  | append a b iha ihb =>
    unfold bared at h ⊢
    split at h
    · cases h
    · rename_i a' ha
      rw [ha] at iha
      have := iha rfl
      have hb := ihb h
      simp only [Doc.ink_append', this, hb]
      exact ⟨rfl, rfl⟩
  | flat d ih | head d ih => exact ih h
  | group o k n d ih => exact ih h
  | _ => exact ⟨rfl, rfl⟩

theorem ink_bared (d : Doc) : ((bared d).2.getD {}).ink ++ (bared d).1.ink = d.ink := by
  induction d with
  | tok t => simp [bared, Token.ink]
  | append a b iha ihb =>
    unfold bared
    split
    · rename_i a' t ha
      rw [ha] at iha
      simp only [Option.getD_some, Doc.ink_append'] at iha ⊢
      rw [← List.append_assoc, iha]
    · rename_i a' ha
      have := bared_none (d := a) (by rw [ha])
      rw [ha] at this
      simp only [Doc.ink_append', this, List.nil_append, ihb]
  | flat d ih | head d ih => simpa [bared] using ih
  | group o h n d ih => simpa [bared] using ih
  | _ => rfl

theorem keeps_stmt {ks : List Kid} (h : Rows ks) : Keeps (stmt ks) ks := by
  unfold stmt
  split
  · rename_i n f rest
    rw [rows_cons] at h
    have hf : Good f := h.1
    simp only
    generalize hw : (if goesOn (f.doc ++ row rest) = true then _ else none : Option Doc) = wrapped
    have hw : ∀ d, wrapped = some d → Edited (f.doc.ink ++ inkOf rest) d.ink := by
      rintro d rfl
      split at hw
      · cases hw
        have hb := ink_bared f.doc
        simp only [Doc.ink_append, Doc.ink_tok, ink_row, Token.ink, List.append_assoc]
        rw [← hb, List.append_assoc]
        refine .append (.refl _) ?_
        rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
        have := Edited.parens (bared f.doc).1.ink
        have ho : ink ['('] = [['(']] := rfl
        have hc : ink [')'] = [[')']] := rfl
        exact .append (by simpa [ho, hc] using this) (.refl _)
      · cases hw
    split
    · rename_i he
      rw [List.isEmpty_iff.1 he] at hw ⊢
      exact ⟨⟨hf.fallback, hf.branch, hf.bare, hf.bits, by simpa using hw, hf.name⟩, by simp⟩
    · exact ⟨⟨by simp, by simp, by simp, by simp, by simpa using hw, by simp⟩, by simp⟩
  · exact keeps_row ks

/-! ## Control -/

theorem ink_headed (ks : List Kid) : (headed ks).ink = inkOf ks := by
  unfold headed
  split
  rename_i front rest hs
  rw [span_append hs]
  simp

theorem keeps_ifForm {ks : List Kid} (h : Rows ks) : Keeps (ifForm ks) ks := by
  unfold ifForm
  split
  rename_i front rest hs
  have hk := span_append hs
  rw [hk, rows_append] at h
  have hb : (Doc.head (row front) ++ .all (rest.map fun
      | .node _ f => f.shape.branch.getD f.doc
      | k => row [k])).ink = inkOf ks := by
    rw [hk, Doc.ink_append, ink_each]
    · simp
    · intro k hk
      split
      · rename_i n f
        cases hf : f.shape.branch with
        | none => rfl
        | some d => exact (h.2 _ hk : Good f).branch d hf
      · simp
  have hd : (if rest.length ≤ 1 then headed ks else .group false none 0 (Doc.head (row front) ++
      .all (rest.map fun
        | .node _ f => f.shape.branch.getD f.doc
        | k => row [k])) : Doc).ink = inkOf ks := by
    split
    · exact ink_headed ks
    · exact hb
  exact ⟨⟨by simp, by rintro d hd'; cases hd'; exact hb.trans hd.symm, by simp, by simp, by simp,
    by simp⟩, hd⟩

theorem ink_withArms {body : Bool} {head : List Kid → Doc} (ks : List Kid)
    (hh : ∀ ls, (head ls).ink = inkOf ls) : (withArms body head ks).ink = inkOf ks := by
  unfold withArms
  split
  rename_i front rest hs
  obtain rfl := span_append hs
  split
  · rename_i o inner c he
    obtain ⟨t, t', rfl⟩ := ends?_eq he
    cases body <;> simp [hh, ink_forms, List.flatMap_map]
  · simp

theorem ink_matchForm (ks : List Kid) : (matchForm ks).ink = inkOf ks :=
  ink_withArms ks fun ls => by simp

theorem ink_handlerForm (ks : List Kid) : (handlerForm ks).ink = inkOf ks := by
  unfold handlerForm
  split
  rename_i front rest hs
  obtain rfl := span_append hs
  split
  · rename_i o inner c he
    obtain ⟨t, t', rfl⟩ := ends?_eq he
    simp [ink_forms, List.flatMap_map]
  · simp

theorem reverse_cons {k : Kid} {ks front : List Kid} (h : ks.reverse = k :: front) :
    ks = front.reverse ++ [k] := by
  rw [← List.reverse_reverse ks, h]; simp

theorem keeps_catchArm {ks : List Kid} (h : Rows ks) : Keeps (catchArm ks) ks := by
  unfold catchArm
  split
  · rename_i n f front hr
    obtain rfl := reverse_cons hr
    simp only [rows_append, rows_cons] at h
    refine ⟨⟨?_, by simp, by simp, by simp, by simp, by simp⟩, by simp⟩
    rintro d hd
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
    simp [(h.2.1 : Good f).fallback d' hd']
  · exact keeps_row ks

/-! ## Operators -/

/-- The ink of some operands and of the operators before them. -/
def operandsInk (os : List (Word × Form)) : List Text := os.flatMap fun o => o.1.ink ++ o.2.doc.ink

theorem ink_operands (ks : List Kid) :
    operandsInk (operands ks).1 ++ inkOf (operands ks).2 = inkOf ks := by
  fun_induction operands ks with
  | case1 t w n f ks ih => simp [operandsInk, ← ih]
  | case2 t w u v n f ks hv ih =>
    have := Trivia.ink_none (t := v.trivia) (by simpa using hv.2.2)
    simp [operandsInk, ← ih, Word.ink, hv.1, hv.2.1, this, show Format.ink ['>', '>']
      = Format.ink ['>'] ++ Format.ink ['>'] from rfl]
  | case3 t w u v n f ks hv => simp [operandsInk]
  | case4 => simp [operandsInk]

theorem ink_chain (os : List (Word × Form)) : ∀ (left : Doc) (last : Option Text),
    (chain left last os).ink = left.ink ++ operandsInk os := by
  induction os with
  | nil => simp [chain, operandsInk]
  | cons o os ih =>
    intro left last
    unfold chain
    simp only [ih]
    split <;> split <;> simp [operandsInk]

theorem keeps_level {ks : List Kid} (h : Rows ks) : Keeps (level ks) ks := by
  unfold level
  split
  · exact keeps_one h
  · rename_i n f rest _
    have := ink_operands rest
    simp only
    split
    · rename_i he
      refine keeps_doc ?_
      rw [List.isEmpty_iff.1 he] at this
      simp [ink_chain, ← this]
    · exact keeps_row _
  · exact keeps_row ks

theorem keeps_fallback {ks : List Kid} (h : Rows ks) : Keeps (fallback ks) ks := by
  unfold fallback
  split
  · exact keeps_one h
  · rename_i n a t w m b
    simp only [rows_cons] at h
    simp only
    split
    · rename_i d hd
      have := (h.2.2.1 : Good b).fallback d hd
      exact ⟨by constructor <;> simp, by simp [this]⟩
    · exact ⟨by constructor <;> simp, by simp⟩
  · exact keeps_row ks

theorem ink_tryForm {t : Word} {e : Form} {rest : List Kid} (h : Rows rest) :
    (tryForm t e rest).ink = t.ink ++ (e.doc.ink ++ inkOf rest) := by
  unfold tryForm
  simp only [Doc.ink_group]
  split
  · rename_i u c n arm
    simp only [rows_cons] at h
    split
    · rename_i a ha
      simp [(h.2.1 : Good arm).fallback a ha]
    · simp
  · rename_i u c arms _
    simp [ink_withArms arms ink_row]
  · simp

theorem keeps_closure (ks : List Kid) : Keeps (closure ks) ks := by
  unfold closure
  split
  · rename_i n body front hr
    obtain rfl := reverse_cons hr
    refine ⟨by constructor <;> simp, ?_⟩
    simp only [Doc.ink_append, inkOf_append, inkOf_cons, inkOf_nil, Kid.ink_node, List.append_nil]
    congr 1
    split
    · rename_i t o rest hk
      rw [hk]
      split
      · rename_i u c inner hr
        obtain rfl := reverse_cons hr
        simp
      · simp
    · simp
  · exact keeps_row ks

theorem keeps_unary {ks : List Kid} (h : Rows ks) : Keeps (unary ks) ks := by
  unfold unary
  split
  · exact ⟨by constructor <;> simp, by simp⟩
  · exact keeps_doc (by simp)
  · simp only [rows_cons] at h
    exact keeps_doc (by simp [ink_tryForm h.2.2])
  · exact keeps_closure _
  · exact keeps_closure _
  · exact keeps_doc (by simp)
  · exact keeps_one h
  · exact keeps_row ks

theorem ink_splice (ks : List Kid) : (splice ks).ink = inkOf ks := ink_rowAs ..

end Stilt.Format
