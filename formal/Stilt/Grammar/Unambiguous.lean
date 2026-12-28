import Stilt.Grammar.Checked

/-!
# Every text has one tree

`IsTree` is what the productions say of a tree, and `Settled` what the rules of the
Reference's chapter add: at each choice that `goesOn` and `goesFirst` list, the tree
goes the way that the rule says. A text has one tree at most that does, the parser
finds it, and an error is at a token that no program goes on with.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The number of a token's class. -/
def Seen.index (u : Seen) : Nat := u.class_.index

/-- `f` is a tree of the tokens `us` as the production `n`: each production generates its symbols,
each token is one that its terminal stands for, and the tokens of the tree are `us`
(syntax.notation, syntax.token-classes). -/
def IsTree (n : Name) (us : List Seen) (f : Forest Term Name Seen) : Prop :=
  (production n).Gen f.syms ∧ grammar.Derives Seen.index f ∧ f.yield = us

/-- `f` settles every choice as the rules say. -/
def Settled (n : Name) (f : Forest Term Name Seen) : Prop :=
  grammar.Obeys Seen.index tables.choices n [production n] f none

/-- Reads tokens as the production `n`. -/
def parseAs (n : Name) (us : List Seen) : Grammar.Answer Term Name Seen :=
  grammar.parse Seen.index tables.bound n us

theorem sound : grammar.Sound tables.rank tables.bound := Grammar.Tables.sound checked

theorem listed : grammar.Listed tables.choices tables.follow := Grammar.Tables.listed checked

theorem goesFirst_special : ∀ n, ∀ t ∈ goesFirst n, grammar.special t := by
  have h : Name.all.all fun n => (goesFirst n).all Term.special := by decide +kernel
  intro n t ht
  exact List.all_eq_true.1 (List.all_eq_true.1 h n n.mem_all) t ht

/-- The parser gives exactly the trees of the grammar that settle its choices as the rules say. So a
text is a type (syntax.types) or an expression (syntax.expressions) exactly when those productions
derive it. -/
theorem parseAs_eq_tree {n : Name} {us : List Seen} {f : Forest Term Name Seen} :
    parseAs n us = .tree f ↔ IsTree n us f ∧ Settled n f := by
  rw [parseAs, Grammar.parse_eq_tree sound]
  constructor
  · rintro ⟨hc, hy⟩
    obtain ⟨⟨r, hr, hg⟩, hd⟩ := hc.derives
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨⟨hg, hd, hy⟩, hc.obeys sound goesFirst_special .start⟩
  · rintro ⟨⟨hg, hd, hy⟩, ho⟩
    exact ⟨Grammar.canon_of_obeys sound listed .start ⟨_, List.mem_singleton_self _, hg⟩ hd ho
      (by simp), hy⟩

/-- The rules settle every ambiguity: no text has two trees that follow them
(syntax.ambiguities). -/
theorem one_tree {n : Name} {us : List Seen} {f f' : Forest Term Name Seen}
    (h : IsTree n us f ∧ Settled n f) (h' : IsTree n us f' ∧ Settled n f') : f = f' := by
  have := parseAs_eq_tree.2 h
  rw [parseAs_eq_tree.2 h'] at this
  cases this
  rfl

/-- A text that isn't a program has an error, and one that is has none. -/
theorem parseAs_total (n : Name) (us : List Seen) :
    (∃ f, parseAs n us = .tree f) ∨ ∃ rest, parseAs n us = .error rest
      ∧ ∀ f, ¬ (IsTree n us f ∧ Settled n f) := by
  cases h : parseAs n us with
  | tree f => exact .inl ⟨f, rfl⟩
  | error rest =>
    refine .inr ⟨rest, rfl, fun f hf => ?_⟩
    rw [parseAs_eq_tree.2 hf] at h
    cases h

/-- A grammar error is at a token that no program goes on with: whatever comes after it, tokens
that begin with those up to it, itself included, are no program (syntax.grammar-errors). -/
theorem parseAs_error {n : Name} {us r : List Seen} {u : Seen}
    (h : parseAs n (us ++ u :: r) = .error (u :: r)) (r' : List Seen)
    (f : Forest Term Name Seen) : ¬ (IsTree n (us ++ u :: r') f ∧ Settled n f) := by
  intro hf
  have := Grammar.parse_eq_error sound h r' f
  exact this ((Grammar.parse_eq_tree sound).1 (parseAs_eq_tree.2 hf))

end Stilt.Grammar
