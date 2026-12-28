import Stilt.Grammar.Rules.Expressions

/-!
# What a quote holds, and where a use stands

Four forms of code are quoted: an expression, as the block that writes it, a type, a pattern and a
field of a record literal (macros.quote). `quote_forms` says that every quote of every text is one of
them, and that the token after `quote` says which, so a tool that knows no name reads it.

A use of a macro stands where its result's form may (macros.procedural-uses, macros.uses).
`use_place` proves that this is a rule of the grammar and not one more to remember. Take a use, with
its trailing block if it has one, out of the tree of a text, and put in its place a form of code as
one parenthesized whole, as a splice stands (macros.splices). The tree is one of the grammar's for one
form of code and for no other: a type where the use stands in a type, a pattern in a pattern and an
expression in an expression. So a use whose macro gives that form expands in place, and one whose
macro gives another has no expansion that a program could hold.
-/

namespace Stilt.Staging.Forms

open Stilt.Grammar Stilt.Lexical

/-- The forms of code that a macro reads and writes: `meta.Expr`, `meta.Type`, `meta.Pattern` and
`meta.FieldInit`. -/
inductive Form | expr | type | pattern | field
  deriving DecidableEq, Repr

def Form.all : List Form := [.expr, .type, .pattern, .field]

theorem Form.mem_all (f : Form) : f ∈ Form.all := by cases f <;> decide

/-! ## Quotes -/

/-- A quote of a form (macros.quote): `quote { … }`, `quote type { … }`, `quote pattern { … }` and
`quote field { … }`. -/
def Form.quoted : Form → List Symbol
  | .expr => [word .quote, node .block]
  | .type => [word .quote, word .type, tok .lbrace, node .type, tok .rbrace]
  | .pattern => [word .quote, .term (.word .pattern), tok .lbrace, node .pattern, tok .rbrace]
  | .field => [word .quote, .term (.word .field), tok .lbrace, node .fieldInit, tok .rbrace]

/-- **A quote has four forms, and its second token says which** (macros.quote): a `{`, which begins a
block, or `type`, `pattern` or `field`.

Missing from macros.quote: the types `meta.Expr`, `meta.Type`, `meta.Pattern` and `meta.FieldInit`,
and that a quote's uses of macros expand in the expansion. -/
theorem quote_forms {k : Trees} {x : Option Seen} (hk : Occurs .quote k x) :
    ∃ f : Form, k.syms = f.quoted ∧ ∀ g : Form, g.quoted[1]? = k.syms[1]? → g = f := by
  have := of_words (q := fun w => Form.all.any fun f => decide (w = f.quoted)) (by decide +kernel) hk
  obtain ⟨f, _, hf⟩ := List.any_eq_true.1 this
  have hf := of_decide_eq_true hf
  refine ⟨f, hf, fun g hg => ?_⟩
  rw [hf] at hg
  cases f <;> cases g <;> first | rfl | exact absurd hg (by decide)

/-- `pattern` and `field` are words of the grammar only after `quote` (macros.quote): no other
production reads them. -/
theorem quote_words {n : Name} {k : Trees} {x : Option Seen} (hk : Occurs n k x) {w : Contextual}
    (hw : w = .pattern ∨ w = .field) (h : (.term (.word w) : Symbol) ∈ k.syms) :
    n = .quote ∧ Preceded (· = some (word .quote)) (· = .term (.word w)) k.syms := by
  have hc := all_names (q := fun n => n = .quote || (production n).every fun s =>
    s ≠ .term (.word .pattern) && s ≠ .term (.word .field)) (by decide +kernel) n
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain rfl := hc.resolve_right fun hn => by
    have := every hn hk _ h
    rcases hw with rfl | rfl <;> simp at this
  refine ⟨rfl, ?_⟩
  rcases hw with rfl | rfl <;> exact preceded (by decide +kernel) hk

/-! ## Uses -/

/-- A form as one whole, in parentheses. A field has none: it stands alone. -/
def Form.whole : Form → List Symbol
  | .expr => [tok .lparen, exprNode false, tok .rparen]
  | .type => [tok .lparen, node .type, tok .rparen]
  | .pattern => [tok .lparen, node .pattern, tok .rparen]
  | .field => [node .fieldInit]

/-- A path of `j + 1` names, as `b.name`. -/
def path : Nat → List Symbol
  | 0 => [.term .lower]
  | j + 1 => path j ++ [tok .dot, .term .lower]

/-- A use of a macro: its path, `!` and its group, and its trailing block (macros.uses). -/
def use (j : Nat) (group : Name) (block : Bool) : List Symbol :=
  path j ++ ([tok .bang, node group] ++ if block then [node .brace] else [])

/-- The form of code that stands in a production where a use may. An `impl` names its type in
itself. -/
def formOf : Name → Option Form
  | .type | .item => some .type
  | .alt => some .pattern
  | .postfix _ => some .expr
  | _ => none

/-- Two points that the same words finish, but for words that begin with one of `ex`. -/
def alike (ex : List Symbol) (p q : Point Term Name) : Bool :=
  p.nullable == q.nullable && (p.heads ++ q.heads).all fun s => ex.contains s ||
    ((p.next s).all ((q.next s).contains ·) && (q.next s).all ((p.next s).contains ·))

theorem alike_gen {ex : List Symbol} {p q : Point Term Name} (h : alike ex p q) {v : List Symbol}
    (hv : ∀ s ∈ ex, v.head? ≠ some s) : p.Gen v ↔ q.Gen v := by
  simp only [alike, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_append, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  cases v with
  | nil => rw [← Point.nullable_iff, ← Point.nullable_iff, hn]
  | cons s v =>
    have hs : s ∉ ex := fun hs => hv s hs rfl
    constructor
    · intro hg
      obtain ⟨r, hr, hg'⟩ := Point.gen_cons.1 hg
      exact Point.gen_cons.2 ⟨r, ((h s (.inl (Point.mem_heads hg))).resolve_left hs).1 r hr, hg'⟩
    · intro hg
      obtain ⟨r, hr, hg'⟩ := Point.gen_cons.1 hg
      exact Point.gen_cons.2 ⟨r, ((h s (.inr (Point.mem_heads hg))).resolve_left hs).2 r hr, hg'⟩

/-- The point after one more name of a path. -/
def another (p : Point Term Name) : Point Term Name := (p.next (tok .dot)).next (.term .lower)

/-- At the point `q` after a use's path, which began at `p`: what goes on after the use is what goes
on after the form `f` as a whole, and no other form can stand at `p`. With no form, no use can. -/
def swaps (p q : Point Term Name) : Option Form → Name → Bool
  | none, g => ((q.next (tok .bang)).next (node g)).isEmpty
  | some f, g =>
    let a := (q.next (tok .bang)).next (node g)
    let b := a.next (node .brace)
    let c := Grammar.pointAfter p f.whole
    a.isEmpty || (alike [node .brace] a c && (b.isEmpty || alike [] b c)
      && Form.all.all fun f' => f' = f || (Grammar.pointAfter p f'.whole).isEmpty)

/-- The check of a use's place, wherever its path begins: not after a `.`, which goes on with one. -/
def useWatch (f : Option Form) : Watch Bool where
  start := false
  step _ s := s = tok .dot
  fine p b := b ||
    let q := p.next (.term .lower)
    let r := another q
    another r = r && [Name.paren, .bracket].all fun g => swaps p q f g && swaps p r f g

/-- Each production that has a `!` has one form of code where a use stands, if any does. -/
def placed (n : Name) : Bool :=
  (production n).every (· ≠ tok .bang) || (useWatch (formOf n)).check n

theorem placed_all : Name.all.all placed := by decide +kernel

theorem path_points {p : Point Term Name}
    (h : another (another (p.next (.term .lower))) = another (p.next (.term .lower))) :
    ∀ j, Grammar.pointAfter p (path j) = p.next (.term .lower) ∨
      Grammar.pointAfter p (path j) = another (p.next (.term .lower))
  | 0 => .inl rfl
  | j + 1 => by
    rw [path, pointAfter_append]
    rcases path_points h j with hj | hj <;> rw [hj]
    · exact .inr rfl
    · exact .inr h

theorem last_dot (f : Option Form) (u : List Symbol) (h : u.getLast? ≠ some (tok .dot)) :
    u.foldl (useWatch f).step false = false := by
  rcases List.eq_nil_or_concat u with rfl | ⟨w, s, rfl⟩
  · rfl
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      ne_eq, Option.some.injEq] at h
    simp [useWatch, h]

theorem not_gen {p : Point Term Name} (h : p.isEmpty = true) (w : List Symbol) : ¬p.Gen w :=
  fun ⟨_, hr, _⟩ => by rw [List.isEmpty_iff.1 h] at hr; cases hr

/-- **A use stands where one form of code may, and nowhere else** (macros.procedural-uses,
macros.uses): wherever a use occurs in the tree of a text, exactly one form can stand in its place as
a whole, with all that is around the use left as it is. `u` is what comes before the use's path, and
`v` what follows the use.

Missing from macros.procedural-uses: that a use whose macro gives another form is E0223, at its
path. -/
theorem use_place {n : Name} {k : Trees} {x : Option Seen} (hk : Occurs n k x) {u v : List Symbol}
    {j : Nat} {g : Name} {b : Bool} (hg : g ∈ [Name.paren, .bracket]) (hs : k.syms = u ++ (use j g b ++ v))
    (hu : u.getLast? ≠ some (tok .dot)) (hb : b = false → v.head? ≠ some (node .brace)) :
    ∃ f, formOf n = some f ∧ ∀ f' : Form, (production n).Gen (u ++ (f'.whole ++ v)) ↔ f' = f := by
  have hn := (Bool.or_eq_true ..▸ all_names placed_all n).resolve_left fun hn =>
    lacks (tok .bang) hn hk (by rw [hs]; simp [use])
  have hone : ∀ {w}, (production n).Gen w ↔ Point.Gen [production n] w := fun {w} =>
    ⟨fun h => ⟨_, List.mem_singleton_self _, h⟩, fun ⟨_, hr, h⟩ => List.mem_singleton.1 hr ▸ h⟩
  have hgen := hone.1 (hs ▸ hk.gen)
  have hfine := Watch.check_at hn (Watch.at_pointAfter .start hgen)
  rw [show (useWatch (formOf n)).start = false from rfl, last_dot _ u hu] at hfine
  rw [gen_pointAfter] at hgen
  simp only [hone, gen_pointAfter (u := u)]
  generalize Grammar.pointAfter [production n] u = p at hfine hgen
  simp only [useWatch, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfine
  have hq : swaps p (Grammar.pointAfter p (path j)) (formOf n) g := by
    rcases path_points hfine.1 j with h | h <;> rw [h]
    · exact (hfine.2 g hg).1
    · exact (hfine.2 g hg).2
  rw [use, List.append_assoc, gen_pointAfter] at hgen
  generalize Grammar.pointAfter p (path j) = q at hq hgen
  have hu : ((q.next (tok .bang)).next (node g)).Gen ((if b then [node .brace] else []) ++ v) := by
    simpa only [List.cons_append, List.nil_append, Point.gen_cons, List.append_assoc] using hgen
  cases hf : formOf n with
  | none => rw [hf] at hq; exact absurd hu (not_gen hq _)
  | some f =>
    rw [hf] at hq
    simp only [swaps, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hq
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hq.resolve_left fun h => not_gen h _ hu
    refine ⟨f, rfl, fun f' => ⟨fun h => ?_, ?_⟩⟩
    · exact (h₃ f' f'.mem_all).resolve_right fun he => not_gen he _ (gen_pointAfter.1 h)
    · rintro rfl
      rw [gen_pointAfter]
      cases b with
      | false => exact (alike_gen h₁ (by simpa using hb rfl)).1 (by simpa using hu)
      | true =>
        have hu := Point.gen_cons.1 (by simpa using hu)
        exact (alike_gen (h₂.resolve_left fun h => not_gen h _ hu) (by simp)).1 hu

/-! ## Examples -/

/-- Whether a word is all of a production. -/
def whole? (n : Name) (w : List Symbol) : Bool := (Grammar.pointAfter [production n] w).nullable

/-- `b.name!( … )` is a type, a pattern and a primary, and only a primary takes a trailing block. -/
example : [Name.type, .alt, .postfix false].map (whole? · (use 1 .paren false)) = [true, true, true] ∧
    [Name.type, .alt, .postfix false, .postfix true].map (whole? · (use 1 .paren true))
      = [false, false, true, false] := by decide +kernel

/-- In each of the three, one form stands as a whole. -/
example : [Name.type, .alt, .postfix false].map (fun n => Form.all.filter fun f => whole? n f.whole)
    = [[.type], [.pattern], [.expr]] := by decide +kernel

/-- No use is a field of a record literal, whatever its macro gives. -/
example : whole? .fieldInit (use 0 .paren false) = false ∧ formOf .fieldInit = none := by decide +kernel

/-- `quote pattern { … }` is a quote, and `quote macro { … }` isn't. -/
example : whole? .quote Form.pattern.quoted = true ∧
    whole? .quote [word .quote, word .macro, tok .lbrace, node .pattern, tok .rbrace] = false := by
  decide +kernel

end Stilt.Staging.Forms
