import Stilt.Grammar.Rules.Trees

/-!
# The tree form's tables, row by row: the forms with blocks

The rest of the table of syntax.tree-form.expressions, as `Stilt.Grammar.Rules.Trees` has its first
rows: the conditions, the loops and the forms that a keyword begins, and the uses of macros.
-/

namespace Stilt.Grammar.Items

open Stilt.Lexical TreeForm

variable {line : Text → Sx} {h : Bool} {x y z : Sx} {xs : List Sx} {is : List Item}
  {a b c d e f g : Seen}

/-- The items before a form's block, when none of them is one. -/
theorem before_block {k : List Item} (hk : ∀ i ∈ k, keywordForm.isBlock i = false)
    {q : Item → Bool} (hq : ∀ i, q i = !keywordForm.isBlock i) :
    (k ++ [N .block y]).takeWhile q = k := by
  rw [List.takeWhile_append_of_pos fun i hi => by rw [hq, hk i hi]; rfl]
  simp [hq, keywordForm.isBlock]

theorem Row.no_block {n : Name} {seps : List Term} (hr : Row n seps xs is) (hn : n ≠ .block) :
    ∀ i ∈ is, keywordForm.isBlock i = false := by
  induction hr with
  | nil => simp
  | node _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by unfold keywordForm.isBlock; split <;> simp_all, ih⟩
  | sep _ _ ih => simpa [keywordForm.isBlock] using ih

theorem Row.of_none {n m : Name} {seps : List Term} (hr : Row n seps xs is) (hn : n ≠ m) :
    Items.of m is = [] := by
  induction hr with
  | nil => rfl
  | node _ ih => simp only [Items.of] at ih; simp [Items.of, hn, ih]
  | sep _ _ ih => simpa [Items.of] using ih

/-! ## Conditions and arms -/

/-- What an `if` prints as, by the items `k` of its condition. -/
theorem ifForm_eq {k : List Item} (hk : ∀ i ∈ k, keywordForm.isBlock i = false) :
    ifForm (L (.keyword .if) a :: (k ++ [N .block y])) = .tagged "if"
      ((if hasWord .let k then [.tagged "let" (nodes k)]
        else if has .colon k then [.tagged "bound" (name k :: nodes k)] else nodes k) ++ [y]) := by
  unfold ifForm
  rw [List.tail_cons, before_block hk (hq := ?_)]
  · simp [nodes]
  · intro i
    cases i with
    | leaf => rfl
    | node n _ => cases n <;> rfl

/-- `(if E BLOCK)` or `(if E BLOCK ELSE)`, where `ELSE` is a block or an `if`, and `E` is a
condition, `(let P E)`, or `(bound T BOUND…)` for a bound test (syntax.tree-form.expressions). -/
theorem if_rows (hb : Row .bound [.punct .plus] xs is) :
    treeOf line .if [L (.keyword .if) a, E true x, N .block y] = [.tagged "if" [x, y]]
      ∧ (∀ n, treeOf line .if [L (.keyword .if) a, E true x, N .block y,
        L (.keyword .else) b, N n z] = [.tagged "if" [x, y, z]])
      ∧ treeOf line .if [L (.keyword .if) a, L (.keyword .let) b, N .pattern x, L (.punct .eq) c,
        E true y, N .block z] = [.tagged "if" [.tagged "let" [x, y], z]]
      ∧ treeOf line .if (L (.keyword .if) a :: L .upperColon b :: L (.punct .colon) c :: is
        ++ [N .block z]) = [.tagged "if" [.tagged "bound" (At b :: xs), z]] := by
  refine ⟨rfl, fun _ => rfl, rfl, ?_⟩
  have hk : ∀ i ∈ L .upperColon b :: L (.punct .colon) c :: is, keywordForm.isBlock i = false := by
    simpa [keywordForm.isBlock] using hb.no_block (by simp)
  have hl : hasWord .let (L .upperColon b :: L (.punct .colon) c :: is) = false := by
    simpa [hasWord, isLeaf] using hb.not_leaf (t := .keyword .let) (by simp)
  have hn : nodes (L .upperColon b :: L (.punct .colon) c :: is) = xs := hb.nodes
  change [ifForm (L (.keyword .if) a :: (L .upperColon b :: L (.punct .colon) c :: is
    ++ [N .block z]))] = _
  rw [ifForm_eq hk, hl, hn]
  rfl

/-- `(arm P E)`, `(arm P (if GUARD) E)` and `(arm P (because "reason") E)`
(syntax.tree-form.expressions). -/
theorem arm_rows (n : Name) (hn : n = .matchArm ∨ n = .catchArm h) (m : Name) :
    treeOf line n [N .pattern x, L (.punct .fatArrow) a, N m y] = [.tagged "arm" [x, y]]
      ∧ treeOf line n [N .pattern x, L (.keyword .if) b, N m z, L (.punct .fatArrow) a, N m y]
        = [.tagged "arm" [x, .tagged "if" [z], y]]
      ∧ treeOf line n [N .pattern x, L (.word .because) b, L .str c, L (.punct .fatArrow) a, N m y]
        = [.tagged "arm" [x, .tagged "because" [.str (spell c.tok)], y]] := by
  rcases hn with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-! ## Loops and annotations -/

/-- `(loop BLOCK)`, `(while E BLOCK)`, `(for P ITERABLE BLOCK)`, whose range is `(.. A B)` or
`(..= A B)`, and `(comptime FORM)` before an `if` or a `for` (syntax.tree-form.expressions). -/
theorem loop_rows :
    treeOf line (.postfix false) [L (.keyword .loop) a, N .block x] = [.tagged "loop" [x]]
      ∧ treeOf line (.postfix false) [L (.keyword .while) a, E true x, N .block y]
        = [.tagged "while" [x, y]]
      ∧ treeOf line (.postfix false) [L (.keyword .for) a, N .pattern x, L (.keyword .in) b,
        N .iterable y, N .block z] = [.tagged "for" [x, y, z]]
      ∧ treeOf line .iterable [E true x] = [x]
      ∧ (∀ p, treeOf line .iterable [E true x, L (.punct p) a, E true y] = [.list [At a, x, y]])
      ∧ treeOf line (.postfix false) [L (.keyword .comptime) a, N .if x] = [.tagged "comptime" [x]]
      ∧ treeOf line (.postfix false) [L (.keyword .comptime) c, L (.keyword .for) a, N .pattern x,
        L (.keyword .in) b, N .iterable y, N .block z]
        = [.tagged "comptime" [.tagged "for" [x, y, z]]] :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- The braces of a form are read up to the one that closes them. -/
theorem braced_eq (hi : ∀ i ∈ is, isPunct .rbrace i = false) :
    braced (is ++ [L (.punct .rbrace) b]) = (is ++ [L (.punct .rbrace) b], []) := by
  have : (is ++ [L (.punct .rbrace) b]).takeWhile (!isPunct .rbrace ·) = is := by
    rw [List.takeWhile_append_of_pos (by simpa using hi)]
    simp [isPunct, isLeaf]
  simp [braced, this, List.drop_append]

/-- `(match E ARM…)`, `(comptime (match E ARM…))` and `(handler EFFECT RETURN? FN…)`, whose answer
type is `(-> T)` when one is written (syntax.tree-form.expressions). -/
theorem brace_rows {ys js : _} (hm : Row .matchArm [.sep, .punct .comma] xs is)
    (hf : Row .fn [.sep] ys js) :
    treeOf line (.postfix false) (L (.keyword .match) a :: E true x :: L (.punct .lbrace) c :: is
        ++ [L (.punct .rbrace) b]) = [.tagged "match" (x :: xs)]
      ∧ treeOf line (.postfix false) (L (.keyword .handler) a :: N .effectRef x
        :: L (.punct .lbrace) c :: js ++ [L (.punct .rbrace) b]) = [.tagged "handler" (x :: ys)]
      ∧ treeOf line (.postfix false) (L (.keyword .handler) a :: N .effectRef x
        :: L (.punct .arrow) d :: N .type y :: L (.punct .lbrace) c :: js
        ++ [L (.punct .rbrace) b]) = [.tagged "handler" (x :: .tagged "->" [y] :: ys)] := by
  have close (k : Keyword) (hk : k = .match ∨ k = .handler) (e : List Item → Sx)
      (he : ∀ is, keywordForm k is = some (e is)) (k' : List Item)
      (hi : ∀ i ∈ k', isPunct .rbrace i = false) :
      treeOf line (.postfix false) (L (.keyword k) a :: k' ++ [L (.punct .rbrace) b])
        = [e (L (.keyword k) a :: k' ++ [L (.punct .rbrace) b])] := by
    have hb := braced_eq (b := b) (is := L (.keyword k) a :: k')
      (by simpa [isPunct, isLeaf] using hi)
    have : primary (L (.keyword k) a :: k' ++ [L (.punct .rbrace) b])
        = (e (L (.keyword k) a :: k' ++ [L (.punct .rbrace) b]), []) := by
      rcases hk with rfl | rfl <;>
      · rw [List.cons_append] at hb ⊢
        simp only [primary, hb, he]
    simp only [treeOf, postfixForm, this]
    rfl
  have h₁ := hm.not_leaf (t := .punct .rbrace) (by simp)
  have h₂ := hf.not_leaf (t := .punct .rbrace) (by simp)
  have hn := hf.nodes
  refine ⟨?_, ?_, ?_⟩
  · refine (close .match (.inl rfl) (fun is => .tagged "match" (nodes is)) (fun _ => rfl)
      (E true x :: L (.punct .lbrace) c :: is) (by simpa [isPunct, isLeaf] using h₁)).trans ?_
    simp only [List.cons_append, nodes_leaf, nodes_node, nodes_append, hm.nodes]
    simp [Items.nodes]
  · refine (close .handler (.inr rfl) _ (fun _ => rfl)
      (N .effectRef x :: L (.punct .lbrace) c :: js) (by simpa [isPunct, isLeaf] using h₂)).trans ?_
    have ha : has .arrow (js ++ [L (.punct .rbrace) b]) = false := by
      simpa [has, isPunct, isLeaf] using hf.not_leaf (t := .punct .arrow) (by simp)
    have hr : of .effectRef (js ++ [L (.punct .rbrace) b]) = [] := by
      have := hf.of_none (m := .effectRef) (by simp)
      simp only [Items.of] at this ⊢
      simp [this]
    change [Sx.tagged "handler" ((x :: of .effectRef (js ++ [L (.punct .rbrace) b]))
      ++ (if has .arrow (js ++ [L (.punct .rbrace) b]) then _ else [])
      ++ nodes (js ++ [L (.punct .rbrace) b]))] = _
    rw [hr, ha, nodes_append, hn, nodes_leaf]
    simp [Items.nodes]
  · refine (close .handler (.inr rfl) _ (fun _ => rfl) (N .effectRef x :: L (.punct .arrow) d
      :: N .type y :: L (.punct .lbrace) c :: js) (by simpa [isPunct, isLeaf] using h₂)).trans ?_
    have hr {m : Name} (hm : Name.fn ≠ m) : of m (js ++ [L (.punct .rbrace) b]) = [] := by
      have := hf.of_none hm
      simp only [Items.of] at this ⊢
      simp [this]
    change [Sx.tagged "handler" ((x :: of .effectRef (js ++ [L (.punct .rbrace) b]))
      ++ [Sx.tagged "->" (y :: of .type (js ++ [L (.punct .rbrace) b]))]
      ++ nodes (js ++ [L (.punct .rbrace) b]))] = _
    rw [hr (by simp), hr (by simp), nodes_append, hn, nodes_leaf]
    simp [Items.nodes]

/-- `(with (H…) BLOCK)`, `(when (x…) BLOCK)` and `(unsafe "reason" BLOCK)`
(syntax.tree-form.expressions). -/
theorem with_rows (hw : Row (.expr .fallback true) [.punct .comma] xs is) :
    treeOf line (.postfix false) (L (.keyword .with) a :: is ++ [N .block y])
        = [.tagged "with" [.list xs, y]]
      ∧ treeOf line (.postfix false) [L (.keyword .when) a, L .lower b, N .block y]
        = [.tagged "when" [.list [At b], y]]
      ∧ treeOf line (.postfix false) [L (.keyword .when) a, L .lower b, L (.punct .comma) c,
        L .lower d, N .block y] = [.tagged "when" [.list [At b, At d], y]]
      ∧ treeOf line (.postfix false) [L (.keyword .unsafe) a, L (.word .because) b, L .str c,
        N .block y] = [.tagged "unsafe" [.str (spell c.tok), y]] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  have hk := hw.no_block (by simp)
  have hk' : ∀ i ∈ L (.keyword .with) a :: is, keywordForm.isBlock i = false := by
    simpa [keywordForm.isBlock] using hk
  have hf : (L (.keyword .with) a :: is ++ [N .block y]).filter (!keywordForm.isBlock ·)
      = L (.keyword .with) a :: is := by
    rw [List.filter_append, List.filter_eq_self.2 (by simpa [keywordForm.isBlock] using hk)]
    simp [keywordForm.isBlock]
  have hb : first? .block (L (.keyword .with) a :: is ++ [N .block y]) = some y := by
    have := hw.of_none (m := .block) (by simp)
    simp only [Items.of] at this
    simp [first?, Items.of, this]
  have hn : nodes (L (.keyword .with) a :: is) = xs := hw.nodes
  have : primary (L (.keyword .with) a :: is ++ [N .block y])
      = (.tagged "with" [.list xs, y], []) := by
    have hl : (L (.keyword .with) a :: is ++ [N .block y]).length
        ≤ (L (.keyword .with) a :: is).length + 1 := by simp
    have hp : ∀ r, primary (L (.keyword .with) a :: r) = (.tagged "with" [.list (nodes
        (((L (.keyword .with) a :: r).take (((L (.keyword .with) a :: r).takeWhile fun
          | .node .block _ => false | _ => true).length + 1)).filter (!keywordForm.isBlock ·))),
        (first? .block ((L (.keyword .with) a :: r).take (((L (.keyword .with) a :: r).takeWhile fun
          | .node .block _ => false | _ => true).length + 1))).getD (.list [])],
        (L (.keyword .with) a :: r).drop (((L (.keyword .with) a :: r).takeWhile fun
          | .node .block _ => false | _ => true).length + 1)) := fun _ => rfl
    rw [List.cons_append, hp, ← List.cons_append, before_block hk' (hq := ?_),
      List.take_of_length_le hl, List.drop_eq_nil_of_le hl, hf, hb, hn]
    · rfl
    · intro i
      cases i with
      | leaf => rfl
      | node n _ => cases n <;> rfl
  simp only [treeOf, postfixForm, this]
  rfl

/-! ## Uses of macros -/

/-- `(macro PATH GROUP…)`, its group and its trailing block unexpanded, where a group is
`(paren T…)`, `(bracket T…)` or `(brace T…)`. Among its tokens, a literal and a piece of an
interpolated string are strings of their text, and any other token is as it is written
(syntax.tree-form.expressions). A use in a type and in a pattern prints alike. -/
theorem macro_rows (n : Name) :
    treeOf line (.postfix h) [L .lower a, L (.punct .bang) b, N n x]
        = [.tagged "macro" [joined [spell a.tok], x]]
      ∧ treeOf line (.postfix false) [L .lower a, L (.punct .bang) b, N n x, N .brace y]
        = [.tagged "macro" [joined [spell a.tok], x, y]]
      ∧ treeOf line .type [L .lower a, L (.punct .bang) b, N n x]
        = [.tagged "macro" [joined [spell a.tok], x]]
      ∧ treeOf line .alt [L .lower a, L (.punct .bang) b, N n x]
        = [.tagged "macro" [joined [spell a.tok], x]]
      ∧ treeOf line .paren (L (.punct .lparen) a :: is ++ [L (.punct .rparen) b])
        = [.tagged "paren" (tokenTrees is)]
      ∧ treeOf line .bracket (L (.punct .lbracket) a :: is ++ [L (.punct .rbracket) b])
        = [.tagged "bracket" (tokenTrees is)]
      ∧ treeOf line .brace (L (.punct .lbrace) a :: is ++ [L (.punct .rbrace) b])
        = [.tagged "brace" (tokenTrees is)]
      ∧ tokenTree a = if a.class_ = .secondHalf then []
        else if a.class_ ∈ [.int, .float, .str, .strHead, .strMid, .strTail, .format]
        then [.str (spell a.tok)] else [At a] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [treeOf, brackets]
  · simp [treeOf, brackets]
  · simp [treeOf, brackets]
  · cases hc : a.class_ <;> simp [tokenTree, hc]

end Stilt.Grammar.Items
