import Stilt.Grammar.Checked

/-!
# Sets of token classes

No two classes have the same number, so the sets that the grammar's tables hold are
sets of classes.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- Every class. -/
def allClasses : List Class :=
  Punct.all.map .punct ++ Keyword.all.map .keyword ++ Contextual.all.map .word
    ++ Contextual.all.map .wordColon
    ++ [.recordBrace, .nameBrace, .firstHalf, .secondHalf, .spliceDollar, .spreadDollar,
      .withoutBrace, .withoutDot, .lower, .lowerColon, .upper, .upperColon, .wildcard, .int, .float,
      .str, .strHead, .strMid, .strTail, .format, .doc, .strayDoc, .endOfFile]

/-- The class with a number. -/
def classOf (i : Nat) : Option Class := allClasses.find? (·.index = i)

theorem classOf_index (c : Class) : classOf c.index = some c := by
  cases c with
  | punct p => cases p <;> decide +kernel
  | keyword k => cases k <;> decide +kernel
  | word w => cases w <;> decide +kernel
  | wordColon w => cases w <;> decide +kernel
  | _ => decide +kernel

theorem Class.index_inj {c d : Class} (h : c.index = d.index) : c = d := by
  have := classOf_index c
  rw [h, classOf_index d] at this
  cases this
  rfl

theorem testBit_setOf {cs : List Class} {x : Nat} :
    (setOf cs).testBit x ↔ ∃ c ∈ cs, c.index = x := by
  have : ∀ (cs : List Class) (n : Nat),
      (cs.foldl (fun n c => n ||| 1 <<< c.index) n).testBit x
        ↔ n.testBit x ∨ ∃ c ∈ cs, c.index = x := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro n
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      simp [or_assoc]
  simpa [setOf] using this cs 0

theorem mem_setOf {cs : List Class} {c : Class} : (setOf cs).testBit c.index ↔ c ∈ cs := by
  rw [testBit_setOf]
  exact ⟨fun ⟨_, hd, h⟩ => Class.index_inj h ▸ hd, fun h => ⟨c, h, rfl⟩⟩

/-- A token that begins a terminal is one of its classes. -/
theorem mem_classes {t : Term} {c : Class} : (grammar.mask t).testBit c.index ↔ c ∈ t.classes := by
  rw [mask_eq, mem_setOf]

end Stilt.Grammar
