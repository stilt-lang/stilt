import Stilt.Grammar.ClassSets
import Stilt.Grammar.Unambiguous
import Stilt.Grammar.Viable

/-!
# What a head can hold

A head is an expression that a block follows, such as the condition of an `if`.
`head_braces` shows that no block, struct literal or record literal stands in one
outside brackets: a `{` there is a pattern's or a type's. `head_inside` shows
that brackets in a head hold whole expressions again.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The productions of heads. -/
def Name.isHead : Name → Bool
  | .expr _ h | .unary h | .postfix h | .catchArm h => h
  | _ => false

/-- How many brackets are open after a terminal: parentheses, square brackets, and the
interpolations of a string. -/
def Term.turn : Term → Nat → Nat
  | .punct .lparen, d | .punct .lbracket, d | .strHead, d => d + 1
  | .punct .rparen, d | .punct .rbracket, d | .strTail, d => d - 1
  | _, d => d

/-- The symbols of a head, each with how many brackets are open before it. Those of a head inside it
are its own, where no bracket is open. -/
def layout : (depth : Nat) → Forest Term Name Seen → List (Nat × Sym Term Name)
  | _, .nil => []
  | d, .leaf t _ r => (d, .term t) :: layout (t.turn d) r
  | d, .node n k r =>
    (if n.isHead ∧ d = 0 then layout 0 k else [(d, .node n)]) ++ layout d r

/-- The braces, of every kind. -/
def braces : List Class := [.punct .lbrace, .recordBrace, .nameBrace]

/-- The productions that can stand in a head outside brackets, but for other heads. The last two
begin with a bracket. -/
def headParts : List Name := [.pattern, .alt, .type, .splice, .paren, .bracket]

/-- Whether a symbol can stand in a head, with `d` brackets open. -/
def fine (d : Nat) : Sym Term Name → Bool
  | .term t => d ≠ 0 || braces.all (· ∉ t.classes)
  | .node n => if d = 0 then n.isHead || n ∈ headParts else !n.isHead

/-- A point of a production, with how many brackets are open there. -/
abbrev Spot := Point Term Name × Nat

def Spot.next (s : Spot) : List Spot :=
  s.1.heads.map fun
    | .term t => (s.1.next (.term t), t.turn s.2)
    | .node n => (s.1.next (.node n), s.2)

def headChecked (n : Name) : Bool :=
  !n.isHead || match Grammar.collect Spot.next 100000 [([production n], 0)] [] with
    | none => false
    | some ss => ss.all fun s => s.1.heads.all (fine s.2)

theorem heads_checked : Name.all.all headChecked := by decide +kernel

/-- The spots of a head's production. -/
inductive Spots (n : Name) : Spot → Prop where
  | start : Spots n ([production n], 0)
  | step {s s' : Spot} : Spots n s → s' ∈ s.next → Spots n s'

theorem spot_fine {n : Name} (hn : n.isHead) {s : Spot} (hs : Spots n s) :
    ∀ x ∈ s.1.heads, fine s.2 x := by
  have := List.all_eq_true.1 heads_checked n n.mem_all
  simp only [headChecked, hn, Bool.not_true, Bool.false_or] at this
  split at this
  · cases this
  · rename_i ss hss
    obtain ⟨h₁, _, h₃⟩ := Grammar.collect_spec hss (by simp)
    have hm : s ∈ ss := by
      induction hs with
      | start => exact h₁ _ (by simp)
      | step _ hs ih => exact h₃ _ ih _ hs
    exact List.all_eq_true.1 (List.all_eq_true.1 this s hm)

theorem layout_fine {p : Point Term Name} {f : Forest Term Name Seen} {rest : List Seen}
    (h : grammar.Canon Seen.index p f rest) {n : Name} (hn : n.isHead) {d : Nat}
    (hs : Spots n (p, d)) : ∀ x ∈ layout d f, fine x.1 x.2 := by
  induction h generalizing n d with
  | nil _ _ => simp [layout]
  | @leaf p t a f rest ht _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact spot_fine hn hs _ ht.1
    · exact ih hn (hs.step (List.mem_map.2 ⟨_, ht.1, rfl⟩)) x hx
  | @node p m kids f rest ht hk _ ihk ihf =>
    obtain ⟨b, w, hb⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil sound.nonempty)
    have hm := (ht b (by rw [hb]; rfl)).1
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · split at hx
      · rename_i h
        exact ihk h.1 .start x hx
      · obtain rfl := List.mem_singleton.1 hx
        exact spot_fine hn hs _ hm
    · exact ihf hn (hs.step (List.mem_map.2 ⟨_, hm, rfl⟩)) x hx

/-- A head inside a head is laid out as part of it. -/
theorem head_descends {m : Name} (hh : m.isHead) {f : Forest Term Name Seen} :
    ∀ {d : Nat}, (0, .node m) ∉ layout d f := by
  induction f with
  | nil => simp [layout]
  | leaf t a r ih => simp [layout, ih]
  | node n k r ihk ihr =>
    intro d hm
    rcases List.mem_append.1 hm with hm | hm
    · split at hm
      · exact ihk hm
      · rename_i hd
        obtain ⟨rfl, rfl⟩ : 0 = d ∧ m = n := by simpa using hm
        exact hd ⟨hh, rfl⟩
    · exact ihr hm

/-- In a head, outside parentheses, square brackets and interpolations, no terminal is a `{`, and
the productions that aren't heads are patterns, types, splices and groups of brackets. So a `{`
there that isn't a pattern's or a type's is no part of the head: it ends it (expressions.heads,
syntax.heads). A block, a struct or record literal and the forms that end in a block hold such a
`{`, so a text that has one there has no tree (expressions.head-contents). -/
theorem head_braces {n : Name} (hn : n.isHead) {us : List Seen} {f : Forest Term Name Seen}
    (h : parseAs n us = .tree f) :
    (∀ t, (0, .term t) ∈ layout 0 f → ∀ c ∈ braces, c ∉ t.classes)
      ∧ ∀ m, (0, .node m) ∈ layout 0 f → m ∈ headParts := by
  have hc := ((Grammar.parse_eq_tree sound).1 h).1
  refine ⟨fun t ht c hc' => ?_, fun m hm => ?_⟩
  · have := layout_fine hc hn .start _ ht
    simp only [fine, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at this
    simpa using List.all_eq_true.1 this c hc'
  · have := layout_fine hc hn .start _ hm
    simp only [fine, ite_true, Bool.or_eq_true, decide_eq_true_eq] at this
    refine this.resolve_left fun hh => ?_
    exact absurd hm (head_descends hh)

/-- Inside parentheses, square brackets and interpolations, a head holds whole expressions and no
other head (syntax.heads). -/
theorem head_inside {n : Name} (hn : n.isHead) {us : List Seen} {f : Forest Term Name Seen}
    (h : parseAs n us = .tree f) {d : Nat} {m : Name} (hd : d ≠ 0)
    (hm : (d, .node m) ∈ layout 0 f) : m.isHead = false := by
  have hc := ((Grammar.parse_eq_tree sound).1 h).1
  have := layout_fine hc hn .start _ hm
  simpa [fine, hd] using this

end Stilt.Grammar
