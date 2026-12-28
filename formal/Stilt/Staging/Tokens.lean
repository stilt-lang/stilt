/-!
# The tokens of a macro's use

A use's groups are balanced tokens (macros.uses), so the model reads them as trees: a token, or
a group of trees between two delimiters. A fragment's form is a list of trees, since no form
takes half of a group.

What the language's parser accepts is a parameter, `Grammar`: which lists of trees are an
expression, a pattern, a type or a block's contents. Two properties of it are assumed: no form
begins with a `,`, a `;` or a `=>` (`Grammar.starts`), and no form goes on past one that stands
right after a shorter form of its kind (`Grammar.ends`). The second is weaker than "no form holds one": the closure `|a, b| a + b` holds a `,`,
and `try f() catch e => 0` a `=>`, but nothing before either is a form that ends there.
`Stilt.Staging.SmallGrammar` gives a grammar with both, and proves the properties of it. That
the grammar of the whole language has them is not proved here.
-/

namespace Stilt.Staging

/-- The delimiters of a group. -/
inductive Delim where
  | paren | bracket | brace
  deriving DecidableEq, Repr

/-- A token, as a macro's patterns tell tokens apart: a `;` stands for an inserted terminator
too, and `atom` for every token that isn't one of the others. -/
inductive Tok where
  | lower (name : String)
  | upper (name : String)
  | comma
  | semi
  | arrow
  | atom (text : String)
  deriving DecidableEq, Repr

/-- Balanced tokens: one token, or a group. -/
inductive Tree where
  | tok (t : Tok)
  | group (d : Delim) (trees : List Tree)
  deriving Repr

/-- The kinds of a fragment (macros.patterns). -/
inductive Kind where
  | expr | block | pattern | type | name | Name
  deriving DecidableEq, Repr

/-- The kinds whose forms have no end of their own, so what follows one in a pattern is
limited (macros.pattern-checks). -/
def Kind.isOpen : Kind → Bool
  | .expr | .pattern | .type => true
  | _ => false

/-- The tokens that may follow an open fragment: `,`, `;` and `=>` (macros.pattern-checks). -/
def Tok.isStop : Tok → Bool
  | .comma | .semi | .arrow => true
  | _ => false

/-- What an open fragment may be followed by: the end of its group, or one of those tokens. -/
def Stops : List Tree → Prop
  | [] => True
  | .tok t :: _ => t.isStop = true
  | .group _ _ :: _ => False

theorem Stops.of_append {t : Tree} {a b : List Tree} (h : Stops (t :: a ++ b)) :
    Stops (t :: a) := by
  cases t <;> exact h

/-- What the language's parser accepts, as far as macros need it. -/
structure Grammar where
  /-- Whether the trees are one form of an open kind, or the contents of a block. -/
  form : Kind → List Tree → Bool
  /-- No form is empty. -/
  nonempty : ∀ k, k.isOpen = true → form k [] = false
  /-- No form begins with a token that ends one. -/
  starts : ∀ k, k.isOpen = true → ∀ t a, form k (.tok t :: a) = true → t.isStop = false
  /-- No form goes on past a token that ends a shorter form of its kind. -/
  ends : ∀ k, k.isOpen = true → ∀ a b, form k a = true → form k (a ++ b) = true → b ≠ [] →
    ¬ Stops b

/-- Whether the trees are one form of a kind: a `lower` or an `Upper` identifier, a block in its
braces, or what the parser accepts (macros.patterns). -/
def Grammar.accepts (G : Grammar) : Kind → List Tree → Bool
  | .name, [.tok (.lower _)] => true
  | .Name, [.tok (.upper _)] => true
  | .block, [.group .brace ts] => G.form .block ts
  | .expr, ts => G.form .expr ts
  | .pattern, ts => G.form .pattern ts
  | .type, ts => G.form .type ts
  | _, _ => false

theorem Grammar.accepts_open (G : Grammar) {k : Kind} (hk : k.isOpen = true) (ts : List Tree) :
    G.accepts k ts = G.form k ts := by
  cases k <;> simp_all [Kind.isOpen, Grammar.accepts]

/-- A form of a kind that isn't open is one tree. -/
theorem Grammar.accepts_one (G : Grammar) {k : Kind} (hk : k.isOpen = false) {ts : List Tree}
    (h : G.accepts k ts = true) : ts.length = 1 := by
  rcases ts with _ | ⟨t, _ | ⟨u, ts⟩⟩ <;> cases k <;> simp_all [Kind.isOpen, Grammar.accepts]

theorem Grammar.accepts_nil (G : Grammar) (k : Kind) : G.accepts k [] = false := by
  cases hk : k.isOpen with
  | true => rw [G.accepts_open hk, G.nonempty k hk]
  | false => cases k <;> simp_all [Kind.isOpen, Grammar.accepts]

/-- Two forms of a kind at the start of one list, each followed by what a fragment of the kind
may be followed by, are the same form: where the rule on followers holds, the longest form is
the only one (macros.pattern-checks and macros.matching). -/
theorem Grammar.form_unique (G : Grammar) {k : Kind} {a b r r' : List Tree}
    (ha : G.accepts k a = true) (hb : G.accepts k b = true) (h : a ++ r = b ++ r')
    (hr : k.isOpen = true → Stops r) (hr' : k.isOpen = true → Stops r') : a = b := by
  cases hk : k.isOpen with
  | false =>
    exact (List.append_inj h (by rw [G.accepts_one hk ha, G.accepts_one hk hb])).1
  | true =>
    rw [G.accepts_open hk] at ha hb
    -- One of the two is a prefix of the other; a longer one goes on past what ends the shorter.
    rcases List.append_eq_append_iff.1 h with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · rcases c with _ | ⟨t, c⟩
      · simp
      · exact absurd (Stops.of_append (hr hk)) (G.ends k hk a (t :: c) ha hb (by simp))
    · rcases c with _ | ⟨t, c⟩
      · simp
      · exact absurd (Stops.of_append (hr' hk)) (G.ends k hk b (t :: c) hb ha (by simp))

end Stilt.Staging
