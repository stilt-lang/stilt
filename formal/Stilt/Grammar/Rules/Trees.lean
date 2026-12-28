import Stilt.Grammar.Rules.TreeLists

/-!
# The tree form's tables, row by row: expressions and statements

Each row of the table of syntax.tree-form.expressions as a theorem, for any subtrees and for lists
of any length: the items on the left are the syntax, and the tree on the right is what they print
as. `x`, `y` and `z` are the trees of the productions in them, `xs` those of a list, and `a`, `b`, …
the tokens. `just formal-syntax` compares the trees of whole files with the compiler's. -/

namespace Stilt.Grammar.Items

open Stilt.Lexical TreeForm

variable {line : Text → Sx} {h : Bool} {x y z : Sx} {xs : List Sx} {is : List Item}
  {a b c d e f : Seen}

/-- An atom of a token's text. -/
abbrev At (a : Seen) : Sx := .atom (spell a.tok)

/-- An expression that prints as `x`. -/
abbrev E (h : Bool) (x : Sx) : Item := N (.expr .fallback h) x

/-! ## Operators and words -/

/-- Operators and the forms that a word begins print as the table says
(syntax.tree-form.expressions): `(OP A B)`, `(else A B)`, `(neg E)`, `(not E)`, `(raise E)`,
`(return)`, `(return E)`, `(resume)`, `(resume E)`, `break` and `continue`. -/
theorem operators :
    (∀ (l : Level) (n m : Name) (p : Punct), l ≠ .fallback →
      treeOf line (.expr l h) [N n x, L (.punct p) a, N m y] = [.list [At a, x, y]])
      ∧ (∀ (n m : Name), treeOf line (.expr .shift h) [N n x, L .firstHalf a, L .secondHalf b,
        N m y] = [.list [At b, x, y]])
      ∧ (∀ (n : Name), treeOf line (.expr .fallback h) [N n x, L (.keyword .else) a, E h y]
        = [.tagged "else" [x, y]])
      ∧ treeOf line (.unary h) [L (.punct .minus) a, N (.unary h) x] = [.tagged "neg" [x]]
      ∧ treeOf line (.unary h) [L (.punct .bang) a, N (.unary h) x] = [.tagged "not" [x]]
      ∧ treeOf line (.unary h) [L (.keyword .raise) a, E h x] = [.tagged "raise" [x]]
      ∧ treeOf line (.unary h) [L (.keyword .return) a] = [.tagged "return" []]
      ∧ treeOf line (.unary h) [L (.keyword .return) a, E h x] = [.tagged "return" [x]]
      ∧ treeOf line (.unary h) [L (.keyword .break) a] = [.atom Keyword.break.text]
      ∧ treeOf line (.unary h) [L (.keyword .continue) a] = [.atom Keyword.continue.text]
      ∧ treeOf line (.unary h) [L (.keyword .resume) a, L (.punct .lparen) b, L (.punct .rparen) c]
        = [.tagged "resume" []]
      ∧ treeOf line (.unary h) [L (.keyword .resume) a, L (.punct .lparen) b, E false x,
        L (.punct .rparen) c] = [.tagged "resume" [x]] := by
  refine ⟨fun l n m p hl => ?_, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  cases l <;> first | exact absurd rfl hl | rfl

/-- `(try E)`, or `(try E (catch ARM…))` with one arm or several (syntax.tree-form.expressions). -/
theorem try_row (hr : Row (.catchArm false) [.sep, .punct .comma] xs is) :
    treeOf line (.unary h) [L (.keyword .try) a, E h x] = [.tagged "try" [x]]
      ∧ treeOf line (.unary h) [L (.keyword .try) a, E h x, L (.keyword .catch) b,
        N (.catchArm h) y] = [.tagged "try" [x, .tagged "catch" [y]]]
      ∧ treeOf line (.unary h) (L (.keyword .try) a :: E h x :: L (.keyword .catch) b
        :: L .armsBrace c :: is ++ [L (.punct .rbrace) d])
        = [.tagged "try" [x, .tagged "catch" xs]] := by
  refine ⟨rfl, rfl, ?_⟩
  change [Sx.tagged "try" ([x] ++ [Sx.tagged "catch" (nodes (is ++ [L (.punct .rbrace) d]))])] = _
  rw [nodes_append, hr.nodes, nodes_leaf]
  simp [Items.nodes]

/-! ## Forms on a first one -/

/-- A part of a call's arguments: `E`, `(inout E)`, `(.. E)`, or a quote's spread. -/
inductive Arg : List Item → Sx → Prop where
  | plain {x : Sx} : Arg [E false x] x
  | inout {a : Seen} {x : Sx} : Arg [L (.keyword .inout) a, E false x] (.tagged "inout" [x])
  | spread {a : Seen} {x : Sx} : Arg [L (.punct .dotDot) a, E false x] (.tagged ".." [x])
  | quoted {x : Sx} : Arg [N .spread x] x

theorem Arg.spec (p : List Item) (x : Sx) (h : Arg p x) : Part p ∧ element p = [x] := by
  cases h <;> exact ⟨⟨by simp, by simp [isPunct, isLeaf]⟩, rfl⟩

/-- What follows a form is on it, from the left (syntax.tree-form.expressions): a field is
`(field E name)`, a call `(call E ARG…)` and an index `(index E E)`. So a method call `e.m(a)` is
`(call (field e m) a)`, a call of a field (syntax.tree-form.normalizations). `rest` is what comes
after. -/
theorem suffix_rows {n : Nat} {rest : List Item} (ha : Elems Arg xs is) :
    suffixes (n + 1) x (L (.punct .dot) a :: L (.punct .dot) b :: rest)
        = suffixes n (.tagged "field" [x, At b]) rest
      ∧ suffixes (n + 1) x (L (.punct .lparen) a :: is ++ L (.punct .rparen) b :: rest)
        = suffixes n (.tagged "call" (x :: xs)) rest
      ∧ suffixes (n + 1) x (L (.punct .lbracket) a :: E false y :: L (.punct .rbracket) b :: rest)
        = suffixes n (.tagged "index" [x, y]) rest := by
  refine ⟨rfl, ?_, rfl⟩
  change suffixes n (.tagged "call" (x :: (parts (group (isPunct .rparen)
    (L (.punct .lparen) a :: is ++ L (.punct .rparen) b :: rest)).1).flatMap element))
      (group (isPunct .rparen) (L (.punct .lparen) a :: is ++ L (.punct .rparen) b :: rest)).2 = _
  rw [group_eq (ha.all (fun p x h => by cases h <;> simp [isPunct, isLeaf])
    fun _ => rfl) rfl, ha.trees Arg.spec]

/-! ## First forms -/

/-- A literal, a name, `self`, `Self` and a hole print as they are written, and the `.` that starts
a key path as `.` (syntax.tree-form.expressions). -/
theorem atoms :
    (∀ t ∈ [Term.lower, .upper, .int, .float, .keyword .true, .keyword .false, .keyword .self,
        .keyword .Self, .punct .question], treeOf line (.postfix h) [L t a] = [At a])
      ∧ treeOf line (.postfix h) [L .str a] = [.str (spell a.tok)]
      ∧ treeOf line (.postfix h) [L (.punct .dot) a, L .lower b]
        = [.tagged "field" [.atom ['.'], At b]] := by
  refine ⟨fun t ht => ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- An element of a tuple or a list: `E`, `(.. E)`, or a quote's spread. -/
inductive Elem : List Item → Sx → Prop where
  | plain {x : Sx} : Elem [E false x] x
  | spread {a : Seen} {x : Sx} : Elem [L (.punct .dotDot) a, E false x] (.tagged ".." [x])
  | quoted {x : Sx} : Elem [N .spread x] x

theorem Elem.spec (p : List Item) (x : Sx) (h : Elem p x) : Part p ∧ element p = [x] := by
  cases h <;> exact ⟨⟨by simp, by simp [isPunct, isLeaf]⟩, rfl⟩

/-- `(tuple E…)` and `(list E…)`, whatever the elements (syntax.tree-form.expressions). -/
theorem list_rows (he : Elems Elem xs is) :
    treeOf line (.postfix h) (L (.punct .lbracket) a :: is ++ [L (.punct .rbracket) b])
        = [.tagged "list" xs]
      ∧ (2 ≤ xs.length → treeOf line (.postfix h) (L (.punct .lparen) a :: is
        ++ [L (.punct .rparen) b]) = [.tagged "tuple" xs]) := by
  have hg {o c : Punct} (hc : c ∈ [Punct.rparen, .rbracket]) :
      group (isPunct c) (L (.punct o) a :: is ++ [L (.punct c) b]) = (is, []) :=
    group_eq (he.all (fun p x h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases h <;> rcases hc with rfl | rfl <;> simp [isPunct, isLeaf]) fun _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> rfl) (by simp [isPunct, isLeaf])
  constructor
  · change [suffixes ((group (isPunct .rbracket) (L (.punct .lbracket) a :: is
      ++ [L (.punct .rbracket) b])).2.length + 1) (.tagged "list" ((parts (group (isPunct .rbracket)
      (L (.punct .lbracket) a :: is ++ [L (.punct .rbracket) b])).1).flatMap element))
      (group (isPunct .rbracket) (L (.punct .lbracket) a :: is
      ++ [L (.punct .rbracket) b])).2] = _
    rw [hg (by simp), he.trees Elem.spec]
    rfl
  · intro hl
    change [suffixes ((group (isPunct .rparen) (L (.punct .lparen) a :: is
      ++ [L (.punct .rparen) b])).2.length + 1) (tuple (group (isPunct .rparen)
      (L (.punct .lparen) a :: is ++ [L (.punct .rparen) b])).1 element)
      (group (isPunct .rparen) (L (.punct .lparen) a :: is ++ [L (.punct .rparen) b])).2] = _
    rw [hg (by simp)]
    have ht := he.trees Elem.spec
    have hn := he.length fun p x h => (Elem.spec p x h).1
    have : tuple is element = .tagged "tuple" xs := by
      unfold tuple
      split
      · rename_i p hp
        rw [hp] at hn
        simp only [List.length_cons, List.length_nil] at hn
        omega
      · rw [ht]
    rw [this]
    rfl

/-- `(e)` is `e`, `(e,)` is a one-element tuple, and `()` is the empty tuple
(syntax.expression-parentheses), so parentheses that only group leave no trace
(syntax.tree-form.normalizations). `(..e)` is a tuple, as a spread makes one. -/
theorem parentheses :
    treeOf line (.postfix h) [L (.punct .lparen) a, E false x, L (.punct .rparen) b] = [x]
      ∧ treeOf line (.postfix h) [L (.punct .lparen) a, E false x, L (.punct .comma) c,
        L (.punct .rparen) b] = [.tagged "tuple" [x]]
      ∧ treeOf line (.postfix h) [L (.punct .lparen) a, L (.punct .rparen) b] = [.tagged "tuple" []]
      ∧ treeOf line (.postfix h) [L (.punct .lparen) a, L (.punct .dotDot) c, E false x,
        L (.punct .rparen) b] = [.tagged "tuple" [.tagged ".." [x]]] := ⟨rfl, rfl, rfl, rfl⟩

/-- A field of a literal, which prints as `.fieldInit` does. -/
inductive Field : List Item → Sx → Prop where
  | field {x : Sx} : Field [N .fieldInit x] x

theorem Field.spec (p : List Item) (x : Sx) (h : Field p x) : Part p ∧ fields.field p = [x] := by
  cases h; exact ⟨⟨by simp, by simp [isPunct, isLeaf]⟩, rfl⟩

theorem Field.no_brace (hf : Elems Field xs is) : ∀ i ∈ is, isPunct .rbrace i = false :=
  hf.all (fun p x h => by cases h; simp [isPunct, isLeaf]) fun _ => rfl

/-- The braces of a literal, after a name or alone, print as the fields between them. -/
theorem braces_eq (hk : ∀ i ∈ is, isPunct .rbrace i = false)
    (hx : (parts is).flatMap fields.field = xs) :
    treeOf line (.postfix false) (L .upper a :: L (.punct .lbrace) b :: is
        ++ [L (.punct .rbrace) c]) = [.tagged "struct" (At a :: xs)]
      ∧ treeOf line (.postfix false) (L .recordBrace b :: is ++ [L (.punct .rbrace) c])
        = [.tagged "record-lit" xs] := by
  have hg (o : Term) : group (isPunct .rbrace) (L o b :: is ++ [L (.punct .rbrace) c]) = (is, []) :=
    group_eq hk rfl
  constructor
  · obtain ⟨j, m, hm⟩ : ∃ j m, is ++ [L (.punct .rbrace) c] = j :: m := by
      cases is <;> exact ⟨_, _, rfl⟩
    have hg := hg (.punct .lbrace)
    rw [List.cons_append, hm] at hg
    rw [List.cons_append, List.cons_append, hm]
    change [suffixes ((group (isPunct .rbrace) (L (.punct .lbrace) b :: j :: m)).2.length + 1)
      (.tagged "struct" (joined [spell a.tok] :: (parts (group (isPunct .rbrace)
        (L (.punct .lbrace) b :: j :: m)).1).flatMap fields.field))
      (group (isPunct .rbrace) (L (.punct .lbrace) b :: j :: m)).2] = _
    rw [hg, hx, joined_one]
    rfl
  · change [suffixes ((group (isPunct .rbrace) (L .recordBrace b :: is
      ++ [L (.punct .rbrace) c])).2.length + 1) (.tagged "record-lit"
      ((parts (group (isPunct .rbrace) (L .recordBrace b :: is
        ++ [L (.punct .rbrace) c])).1).flatMap fields.field)) (group (isPunct .rbrace)
      (L .recordBrace b :: is ++ [L (.punct .rbrace) c])).2] = _
    rw [hg, hx]
    rfl

/-- `(struct PATH (FIELD E)…)`, `(record-lit (FIELD E)…)`, and with `(.. E)` first for an update
(syntax.tree-form.expressions). A field `f` alone is `f: f` (syntax.tree-form.normalizations). -/
theorem record_rows (hf : Elems Field xs is) :
    treeOf line (.postfix false) (L .upper a :: L (.punct .lbrace) b :: is
        ++ [L (.punct .rbrace) c]) = [.tagged "struct" (At a :: xs)]
      ∧ treeOf line (.postfix false) (L .upper a :: L (.punct .lbrace) b :: L (.punct .dotDot) d
        :: E false x :: L (.punct .comma) e :: is ++ [L (.punct .rbrace) c])
        = [.tagged "struct" (At a :: .tagged ".." [x] :: xs)]
      ∧ treeOf line (.postfix false) (L .recordBrace b :: L .lower a :: L (.punct .colon) d
        :: E false x :: L (.punct .comma) e :: is ++ [L (.punct .rbrace) c])
        = [.tagged "record-lit" (.list [At a, x] :: xs)]
      ∧ treeOf line (.postfix false) (L .recordBrace b :: L (.punct .dotDot) d :: E false x
        :: L (.punct .comma) e :: is ++ [L (.punct .rbrace) c])
        = [.tagged "record-lit" (.tagged ".." [x] :: xs)]
      ∧ treeOf line .fieldInit [L .lower a] = [.list [At a, At a]]
      ∧ treeOf line .fieldInit [L .lower a, L (.punct .colon) b, E false x] = [.list [At a, x]]
      ∧ treeOf line .fieldInit [N .splice y, L (.punct .colon) b, E false x] = [.list [y, x]]
      ∧ treeOf line .fieldInit [N .spread x] = [x] := by
  have hb := Field.no_brace hf
  have hx := hf.trees Field.spec
  have after {p : List Item} {y : Sx} (hp : Part p) (hy : fields.field p = [y])
      (hr : ∀ i ∈ p, isPunct .rbrace i = false) :
      (∀ i ∈ p ++ L (.punct .comma) e :: is, isPunct .rbrace i = false)
        ∧ (parts (p ++ L (.punct .comma) e :: is)).flatMap fields.field = y :: xs := by
    refine ⟨fun i hm => ?_, by rw [parts_comma hp, List.flatMap_cons, hx, hy]; rfl⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact hr i hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · rfl
      · exact hb i hm
  have update := after (p := [L (.punct .dotDot) d, E false x]) (y := .tagged ".." [x])
    ⟨by simp, by simp [isPunct, isLeaf]⟩ rfl (by simp [isPunct, isLeaf])
  have first := after (p := [L .lower a, L (.punct .colon) d, E false x]) (y := .list [At a, x])
    ⟨by simp, by simp [isPunct, isLeaf]⟩ rfl (by simp [isPunct, isLeaf])
  exact ⟨(braces_eq hb hx).1, (braces_eq update.1 update.2).1,
    (braces_eq (a := a) first.1 first.2).2, (braces_eq (a := a) update.1 update.2).2,
    rfl, rfl, rfl, rfl⟩

/-! ## Strings and quotes -/

/-- An interpolated string is `(interp PART…)`, whose parts are its texts, but the empty ones
(syntax.tree-form.normalizations), and `(splice EXPR)` or `(splice EXPR "spec")`
(syntax.tree-form.expressions). -/
theorem interp_rows :
    treeOf line (.postfix h) [L .strHead a, E false x, L .strTail b]
        = [.tagged "interp" (interpolated [L .strHead a, E false x, L .strTail b])]
      ∧ (∀ t rest, interpolated (L t a :: rest)
        = (if spell a.tok = [] then [] else [.str (spell a.tok)]) ++ interpolated rest)
      ∧ (∀ rest, interpolated (E false x :: L .format a :: rest)
        = .tagged "splice" [x, .str (spell a.tok)] :: interpolated rest)
      ∧ (∀ t, t ≠ .format → ∀ rest, interpolated (E false x :: L t a :: rest)
        = .tagged "splice" [x] :: interpolated (L t a :: rest))
      ∧ interpolated [] = [] := by
  refine ⟨rfl, fun t rest => ?_, fun _ => rfl, fun t ht rest => ?_, rfl⟩
  · rw [interpolated]
    cases spell a.tok <;> rfl
  · cases t <;> first | exact absurd rfl ht | rfl

/-- `(quote BLOCK)` and the quotes of a type, a pattern and a field, and what stands for a splice
and a spread in them (syntax.tree-form.expressions). A splice stands where the form it fills does.
-/
theorem quote_rows {n : Nat} {rest : List Item} :
    treeOf line .quote [L (.keyword .quote) a, N .block x] = [.tagged "quote" [x]]
      ∧ treeOf line .quote [L (.keyword .quote) a, L (.keyword .type) b, L (.punct .lbrace) c,
        N .type x, L (.punct .rbrace) d] = [.tagged "quote-type" [x]]
      ∧ treeOf line .quote [L (.keyword .quote) a, L (.word .pattern) b, L (.punct .lbrace) c,
        N .pattern x, L (.punct .rbrace) d] = [.tagged "quote-pattern" [x]]
      ∧ treeOf line .quote [L (.keyword .quote) a, L (.word .field) b, L (.punct .lbrace) c,
        N .fieldInit x, L (.punct .rbrace) d] = [.tagged "quote-field" [x]]
      ∧ treeOf line .splice [L .splice a, L .lower b] = [.tagged "$" [At b]]
      ∧ treeOf line .splice [L .splice a, L (.punct .lparen) b, E false x, L (.punct .rparen) c]
        = [.tagged "$" [x]]
      ∧ treeOf line .spread [L .spread a, L (.punct .dotDot) b, L .lower c] = [.tagged "$.." [At c]]
      ∧ treeOf line .spread [L .spread a, L (.punct .dotDot) b, L (.punct .lparen) c, E false x,
        L (.punct .rparen) d] = [.tagged "$.." [x]]
      ∧ (∀ n', n' = Name.quote ∨ n' = .splice → treeOf line (.postfix false) [N n' x] = [x])
      ∧ suffixes (n + 1) y (L (.punct .dot) a :: N .splice x :: rest)
        = suffixes n (.tagged "field" [y, x]) rest := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hn => ?_, rfl⟩
  rcases hn with rfl | rfl <;> rfl

/-! ## Closures, blocks and statements -/

/-- A closure's parameter: a pattern, `(: P T)` with a type, `(inout x)` or `(inout x T)`. -/
inductive Param : List Item → Sx → Prop where
  | pattern {x : Sx} : Param [N .alt x] x
  | typed {x y : Sx} {a : Seen} : Param [N .alt x, L (.punct .colon) a, N .type y]
      (.tagged ":" [x, y])
  | inout {a b : Seen} : Param [L (.keyword .inout) a, L .lower b] (.tagged "inout" [At b])
  | inoutTyped {a b c : Seen} {y : Sx} :
      Param [L (.keyword .inout) a, L .lower b, L (.punct .colon) c, N .type y]
        (.tagged "inout" [At b, y])

theorem Param.spec (p : List Item) (x : Sx) (h : Param p x) : Part p ∧ closureParam p = [x] := by
  cases h <;> exact ⟨⟨by simp, by simp [isPunct, isLeaf]⟩, rfl⟩

/-- `(closure (PARAM…) E)` (syntax.tree-form.expressions). -/
theorem closure_rows (hp : Elems Param xs is) :
    treeOf line (.unary h) (L (.punct .pipe) a :: is ++ [L (.punct .pipe) b, E h x])
        = [.tagged "closure" [.list xs, x]]
      ∧ treeOf line (.unary h) [L (.punct .pipePipe) a, E h x]
        = [.tagged "closure" [.list [], x]] := by
  refine ⟨?_, rfl⟩
  change [Sx.tagged "closure" (.list ((parts (group (isPunct .pipe) (L (.punct .pipe) a :: is
    ++ L (.punct .pipe) b :: [E h x])).1).flatMap closureParam) :: nodes (group (isPunct .pipe)
    (L (.punct .pipe) a :: is ++ L (.punct .pipe) b :: [E h x])).2)] = _
  rw [group_eq (hp.all (fun p x h => by cases h <;> simp [isPunct, isLeaf]) fun _ => rfl) rfl,
    hp.trees Param.spec]
  rfl

/-- `(block STMT…)`, and the statements: `(let P E)` and `(var P E)`, with `(: P T)` for a pattern
that has a type, `(assert E)`, `(yield E)`, `(= PLACE E)` or `(OP= PLACE E)`, and an expression's
own tree (syntax.tree-form.expressions). -/
theorem statement_rows (hs : Row .stmt [.sep] xs is) :
    treeOf line .block (L (.punct .lbrace) a :: is ++ [L (.punct .rbrace) b])
        = [.tagged "block" xs]
      ∧ (∀ k ∈ [Keyword.let, .var], treeOf line .stmt [L (.keyword k) a, N .pattern x,
          L (.punct .eq) b, E false y] = [.list [.atom k.text, x, y]]
        ∧ treeOf line .stmt [L (.keyword k) a, N .pattern x, L (.punct .colon) c, N .type z,
          L (.punct .eq) b, E false y] = [.list [.atom k.text, .tagged ":" [x, z], y]])
      ∧ (∀ k ∈ [Keyword.assert, .yield], treeOf line .stmt [L (.keyword k) a, E false x]
        = [.list [.atom k.text, x]])
      ∧ (∀ p, treeOf line .stmt [E false x, L (.punct p) a, E false y] = [.list [At a, x, y]])
      ∧ treeOf line .stmt [E false x] = [x] := by
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun _ => rfl, rfl⟩
  · change [Sx.tagged "block" (nodes (is ++ [L (.punct .rbrace) b]))] = _
    rw [nodes_append, hs.nodes, nodes_leaf]
    simp [Items.nodes]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl

end Stilt.Grammar.Items
