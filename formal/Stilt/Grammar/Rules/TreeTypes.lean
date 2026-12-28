import Stilt.Grammar.Rules.TreeForms

/-!
# The tree form's tables, row by row: types and patterns

The rows of syntax.tree-form.types and syntax.tree-form.patterns, as `Stilt.Grammar.Rules.Trees` has
those of expressions, and what the tree form leaves out of a text (syntax.tree-form.normalizations).
-/

namespace Stilt.Grammar.Items

open Stilt.Lexical TreeForm

variable {line : Text → Sx} {h : Bool} {x y z : Sx} {xs : List Sx} {is : List Item}
  {a b c d e f : Seen}

/-! ## Paths -/

/-- The items of a path: names, with a `.` between each two. -/
inductive Names : List Text → List Item → Prop where
  | one {i : Item} {w : Text} : nameText i = some w → Names [w] [i]
  | more {i : Item} {w : Text} {ws : List Text} {is : List Item} {a : Seen} :
      nameText i = some w → Names ws is → Names (w :: ws) (i :: L (.punct .dot) a :: is)

/-- A path is read as all its names (syntax.tree-form.conventions), up to what isn't a `.`. -/
theorem path_eq {ws : List Text} (hn : Names ws is) {rest : List Item}
    (hr : ∀ i ∈ rest.head?, isPunct .dot i = false) : path (is ++ rest) = (ws, rest) := by
  induction hn with
  | @one i w hw =>
    match rest with
    | [] => simp [path, hw]
    | [j] => simp [path, hw]
    | j :: k :: rest => simp [path, hw, hr j (by simp)]
  | @more i w ws is a hw hn ih =>
    obtain ⟨j, js, rfl, hj⟩ : ∃ j js, is = j :: js ∧ (nameText j).isSome := by
      cases hn with
      | one h => exact ⟨_, _, rfl, by simp [h]⟩
      | more h _ => exact ⟨_, _, rfl, by simp [h]⟩
    have hd : isPunct .dot (L (.punct .dot) a) = true := rfl
    simp only [List.cons_append] at ih ⊢
    rw [path, hw]
    simp only [hd, hj, Bool.and_self, ite_true, ih]

/-! ## Types -/

/-- An argument of a type: a type, or a literal as it is written. -/
inductive TypeArg : List Item → Sx → Prop where
  | type {x : Sx} : TypeArg [N .type x] x
  | int {a : Seen} : TypeArg [L .int a] (At a)
  | minus {a b : Seen} : TypeArg [L (.punct .minus) a, L .int b]
      (.atom (spell a.tok ++ spell b.tok))
  | bool {a : Seen} {k : Keyword} : k = .true ∨ k = .false →
      TypeArg [L (.keyword k) a] (At a)

theorem TypeArg.spec (p : List Item) (x : Sx) (h : TypeArg p x) :
    Part p ∧ typeArg p = [x] ∧ ∀ i ∈ p, isLeaf .close i = false := by
  cases h with
  | type | int | minus =>
    exact ⟨⟨by simp, by simp [isPunct, isLeaf]⟩, by simp [typeArg, nodes], by simp [isLeaf]⟩
  | bool hk =>
    rcases hk with rfl | rfl <;>
      exact ⟨⟨by simp, by simp [isPunct, isLeaf]⟩, by simp [typeArg, nodes], by simp [isLeaf]⟩

/-- An element of a tuple, or a function type's parameter: `T`, `(.. T)` or `(inout T)`. -/
inductive ParamType : List Item → Sx → Prop where
  | plain {x : Sx} : ParamType [N .type x] x
  | spread {a : Seen} {x : Sx} : ParamType [L (.punct .dotDot) a, N .type x] (.tagged ".." [x])
  | inout {a : Seen} {x : Sx} : ParamType [L (.keyword .inout) a, N .type x] (.tagged "inout" [x])

theorem ParamType.spec (p : List Item) (x : Sx) (h : ParamType p x) :
    Part p ∧ (spreadOr p).map (withMode p) = [x] := by
  cases h <;> exact ⟨⟨by simp, by simp [isPunct, isLeaf]⟩, rfl⟩

/-- The result and the row of a function type, when they are written. -/
def resultRow (a b : Seen) : Option Sx → Option Sx → List Item
  | none, none => []
  | some r, none => [L (.punct .arrow) a, N .type r]
  | none, some w => [L (.punct .slash) b, N .row w]
  | some r, some w => [L (.punct .arrow) a, N .type r, L (.punct .slash) b, N .row w]

/-- A type prints as the table says (syntax.tree-form.types): its path, or `(PATH T…)` with its
arguments; `(record-type (FIELD T)…)`, ending with `..` for an open one; and
`(fn (PARAM_TYPE…) RETURN ROW)`, where a missing return type is `(tuple)` and a missing row `(row)`
(syntax.tree-form.normalizations). -/
theorem type_rows {ys zs : List Sx} {js ks : List Item} (ht : Elems TypeArg xs is)
    (hf : Row .field [.punct .comma] ys js) (hp : Elems ParamType zs ks) (r w : Option Sx) :
    treeOf line .type [L .upper a] = [At a]
      ∧ treeOf line .type (L .upper a :: L (.punct .lt) b :: is ++ [L .close c])
        = [.list (At a :: xs)]
      ∧ treeOf line .type (L (.punct .lbrace) a :: js ++ [L (.punct .rbrace) b])
        = [.tagged "record-type" ys]
      ∧ treeOf line .type (L (.punct .lbrace) a :: js ++ [L (.punct .dotDot) c,
        L (.punct .rbrace) b]) = [.tagged "record-type" (ys ++ [.atom ['.', '.']])]
      ∧ treeOf line .fnType (L (.keyword .fn) a :: L (.punct .lparen) b :: ks
        ++ L (.punct .rparen) c :: resultRow d e r w)
        = [.tagged "fn" [.list zs, r.getD (.tagged "tuple" []), w.getD (.tagged "row" [])]] := by
  have hc : ∀ i ∈ js, isPunct .rbrace i = false := hf.not_leaf (by simp)
  have hd : ∀ i ∈ js, isPunct .dotDot i = false := hf.not_leaf (by simp)
  have hn := hf.nodes
  have one (rest : List Item) (hr : ∀ i ∈ rest.head?, isPunct .dot i = false) :
      path (L .upper a :: rest) = ([spell a.tok], rest) := path_eq (.one rfl) hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change [applied (joined [spell a.tok]) [] typeArg] = _
    rw [joined_one]
    rfl
  · have hp : ∀ r, treeOf line .type (L .upper a :: r) = [match (path (L .upper a :: r)).2 with
        | .leaf (.punct .bang) _ :: rest =>
          .tagged "macro" (joined (path (L .upper a :: r)).1 :: nodes rest)
        | _ => applied (joined (path (L .upper a :: r)).1) (path (L .upper a :: r)).2 typeArg] :=
      fun _ => rfl
    rw [List.cons_append, hp, one _ (by simp [isPunct, isLeaf]), joined_one]
    change [Sx.list (At a :: (parts (group (isLeaf .close)
      (L (.punct .lt) b :: is ++ L .close c :: [])).1).flatMap typeArg)] = _
    rw [group_eq (ht.all (fun p x h => (TypeArg.spec p x h).2.2) fun _ => rfl) rfl,
      ht.trees fun p x h => ⟨(TypeArg.spec p x h).1, (TypeArg.spec p x h).2.1⟩]
  · change [recordType (L (.punct .lbrace) a :: (js ++ [L (.punct .rbrace) b]))] = _
    have : has .dotDot (L (.punct .lbrace) a :: (js ++ [L (.punct .rbrace) b])) = false := by
      simpa [has, isPunct, isLeaf] using hd
    rw [recordType, this, nodes_leaf, nodes_append, hn, nodes_leaf]
    simp [nodes]
  · change [recordType (L (.punct .lbrace) a :: (js ++ [L (.punct .dotDot) c,
      L (.punct .rbrace) b]))] = _
    have : has .dotDot (L (.punct .lbrace) a :: (js ++ [L (.punct .dotDot) c,
        L (.punct .rbrace) b])) = true := by simp [has, isPunct, isLeaf]
    rw [recordType, this, nodes_leaf, nodes_append, hn, nodes_leaf, nodes_leaf]
    simp [nodes]
  · have hg := group_eq (rest := resultRow d e r w) (o := L (.punct .lparen) b)
      (hp.all (q := isPunct .rparen) (fun p x h => by cases h <;> simp [isPunct, isLeaf])
        fun _ => rfl) (c := L (.punct .rparen) c) rfl
    have hf : ∀ k, treeOf line .fnType (L (.keyword .fn) a :: L (.punct .lparen) b :: k)
        = [.tagged "fn" ([.list
            ((parts (group (isPunct .rparen) (L (.punct .lparen) b :: k)).1).flatMap
              fun p => (spreadOr p).map (withMode p)),
            result (group (isPunct .rparen) (L (.punct .lparen) b :: k)).2,
            TreeForm.row (group (isPunct .rparen) (L (.punct .lparen) b :: k)).2]
          ++ if ((group (isPunct .rparen) (L (.punct .lparen) b :: k)).2.dropWhile
              (!isLeaf .withoutBrace ·)).isEmpty then [] else [.tagged "without"
              (((group (isPunct .rparen) (L (.punct .lparen) b :: k)).2.dropWhile
                (!isLeaf .withoutBrace ·)).flatMap fun
                | .leaf (.word w) _ => [.atom w.text]
                | _ => [])])] := fun _ => rfl
    simp only [List.cons_append] at hg ⊢
    rw [hf, hg, hp.trees ParamType.spec]
    cases r <;> cases w <;> rfl

/-- `()` is the empty tuple, `(T)` is `T`, and `(T,)` is a one-element tuple
(syntax.type-parentheses), so parentheses that only group leave no trace
(syntax.tree-form.normalizations). -/
theorem type_parentheses :
    treeOf line .type [L (.punct .lparen) a, L (.punct .rparen) b] = [.tagged "tuple" []]
      ∧ treeOf line .type [L (.punct .lparen) a, N .type x, L (.punct .rparen) b] = [x]
      ∧ treeOf line .type [L (.punct .lparen) a, N .type x, L (.punct .comma) c,
        L (.punct .rparen) b] = [.tagged "tuple" [x]]
      ∧ treeOf line .type [L (.punct .lparen) a, N .type x, L (.punct .comma) c, N .type y,
        L (.punct .rparen) b] = [.tagged "tuple" [x, y]] := ⟨rfl, rfl, rfl, rfl⟩

/-- A row is `(row ELEMENT…)`, whose elements are `io`, `async`, `(raise T)`, an effect as a type
is, or a variable, and a handler type `(handler EFFECT RETURN? ROW)`, whose `RETURN` is `(-> T)`
when one is written (syntax.tree-form.types). -/
theorem row_rows :
    treeOf line .row [L (.word .io) a] = [.tagged "row" [.atom Contextual.io.text]]
      ∧ treeOf line .row [L (.keyword .async) a] = [.tagged "row" [.atom Keyword.async.text]]
      ∧ treeOf line .row [L (.keyword .raise) a, L (.punct .lt) b, N .type x, L .close c]
        = [.tagged "row" [.tagged "raise" [x]]]
      ∧ treeOf line .row [L .lower a] = [.tagged "row" [joined [spell a.tok]]]
      ∧ treeOf line .row [L .upper a, L (.punct .lt) b, N .type x, L .close c]
        = [.tagged "row" [.list [joined [spell a.tok], x]]]
      ∧ treeOf line .row [L (.punct .lbrace) a, L (.punct .rbrace) b] = [.tagged "row" []]
      ∧ treeOf line .row [L (.punct .lbrace) a, L (.word .io) b, L (.punct .comma) c, L .lower d,
        L (.punct .rbrace) e]
        = [.tagged "row" [.atom Contextual.io.text, joined [spell d.tok]]]
      ∧ treeOf line .type [L (.keyword .handler) a, N .effectRef x]
        = [.tagged "handler" [x, .tagged "row" []]]
      ∧ treeOf line .type [L (.keyword .handler) a, N .effectRef x, L (.punct .arrow) b, N .type y,
        L (.punct .slash) c, N .row z] = [.tagged "handler" [x, .tagged "->" [y], z]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A polymorphic function type has its generics first, and one with limits has them last, in the
order written (syntax.tree-form.types). -/
theorem fn_type_rows :
    treeOf line .fnType [L (.keyword .fn) a, L (.punct .lt) b, L .upper c, L .close d,
        L (.punct .lparen) e, N .type x, L (.punct .rparen) f]
        = [.tagged "fn" [.list [At c], .list [x], .tagged "tuple" [], .tagged "row" []]]
      ∧ (∀ v w, treeOf line .fnType [L (.keyword .fn) a, L (.punct .lparen) b, L (.punct .rparen) c,
          L .withoutBrace d, L (.punct .lbrace) e, L (.word v) f, L (.punct .comma) f,
          L (.word w) f, L (.punct .rbrace) f]
        = [.tagged "fn" [.list [], .tagged "tuple" [], .tagged "row" [],
          .tagged "without" [.atom v.text, .atom w.text]]]) := ⟨rfl, fun _ _ => rfl⟩

/-! ## Patterns -/

/-- The end of a pattern, past what has no `..`. -/
theorem rest_eq {k r : List Item} (hk : ∀ i ∈ k, isPunct .dotDot i = false) :
    TreeForm.rest (k ++ r) = TreeForm.rest r := by
  unfold TreeForm.rest
  rw [List.dropWhile_append_of_pos (by simpa using hk)]

/-- A pattern prints as the table says (syntax.tree-form.patterns): a name, a wildcard and a literal
as they are, `(PATH P…)`, `(record PATH (FIELD P)…)`, `(record _ (FIELD P)…)`, `(tuple P…)`,
`(list P…)`, with `..` or `(.. rest)` last when it has a rest, and `(or P…)`. A negative number
starts with `-`, a field `f` alone is `(f f)`, and `(p)` is `p`. -/
theorem pattern_rows {ys zs : List Sx} {js ks : List Item}
    (hp : Row .pattern [.punct .comma] xs is) (hf : Row .fieldPattern [.punct .comma] ys js)
    (ho : Row .alt [.punct .pipe] zs ks) (hz : 2 ≤ zs.length) :
    (∀ t ∈ [Term.lower, .upper, .wildcard, .int, .keyword .true, .keyword .false],
        treeOf line .alt [L t a] = [At a])
      ∧ treeOf line .alt [L .str a] = [.str (spell a.tok)]
      ∧ treeOf line .alt [L (.punct .minus) a, L .int b]
        = [.atom (spell a.tok ++ spell b.tok)]
      ∧ treeOf line .alt (L .upper a :: L (.punct .lparen) b :: is ++ [L (.punct .rparen) c])
        = [.list (At a :: xs)]
      ∧ treeOf line .alt (L .upper a :: L (.punct .lbrace) b :: js ++ [L (.punct .rbrace) c])
        = [.tagged "record" (At a :: ys)]
      ∧ treeOf line .alt (L .upper a :: L (.punct .lbrace) b :: js ++ [L (.punct .dotDot) d,
        L (.punct .rbrace) c]) = [.tagged "record" (At a :: ys ++ [.atom ['.', '.']])]
      ∧ treeOf line .alt (L (.punct .lbrace) b :: js ++ [L (.punct .rbrace) c])
        = [.tagged "record" (.atom ['_'] :: ys)]
      ∧ treeOf line .alt (L (.punct .lbracket) b :: is ++ [L (.punct .rbracket) c])
        = [.tagged "list" xs]
      ∧ treeOf line .alt (L (.punct .lbracket) b :: is ++ [L (.punct .dotDot) d, L .lower e,
        L (.punct .rbracket) c]) = [.tagged "list" (xs ++ [.tagged ".." [At e]])]
      ∧ treeOf line .alt [L (.punct .lparen) b, N .pattern x, L (.punct .rparen) c] = [x]
      ∧ treeOf line .fieldPattern [L .lower a] = [.list [At a, At a]]
      ∧ treeOf line .fieldPattern [L .lower a, L (.punct .colon) b, N .pattern x]
        = [.list [At a, x]]
      ∧ treeOf line .pattern [N .alt x] = [x]
      ∧ treeOf line .pattern ks = [.tagged "or" zs] := by
  have hd : ∀ i ∈ js, isPunct .dotDot i = false := hf.not_leaf (by simp)
  have hd' : ∀ i ∈ is, isPunct .dotDot i = false := hp.not_leaf (by simp)
  have hn := hf.nodes
  have hn' := hp.nodes
  have one (rest : List Item) (hr : ∀ i ∈ rest.head?, isPunct .dot i = false) :
      path (L .upper a :: rest) = ([spell a.tok], rest) := path_eq (.one rfl) hr
  have named : ∀ r, treeOf line .alt (L .upper a :: r) = [match path (L .upper a :: r) with
      | ([], _) => .atom ((L .upper a :: r).flatMap fun
        | .leaf _ a => spell a.tok | .node _ _ => [])
      | (ws, .leaf (.punct .bang) _ :: more) => .tagged "macro" (joined ws :: nodes more)
      | (ws, .leaf (.punct .lbrace) _ :: more) =>
        .tagged "record" (joined ws :: nodes more ++ TreeForm.rest more)
      | (ws, .leaf (.punct .lparen) _ :: more) => .list (joined ws :: nodes more)
      | (ws, _) => joined ws] := fun _ => rfl
  refine ⟨fun t ht => ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [treeOf, alt, path, nameText, joined_one]
  · simp [treeOf, alt, path, nameText]
  · rw [List.cons_append, named, one _ (by simp [isPunct, isLeaf])]
    simpa [joined_one, nodes] using hn'
  · rw [List.cons_append, named, one _ (by simp [isPunct, isLeaf])]
    change [Sx.tagged "record" (joined [spell a.tok] :: nodes (js ++ [L (.punct .rbrace) c])
      ++ TreeForm.rest (js ++ [L (.punct .rbrace) c]))] = _
    rw [rest_eq hd, joined_one, nodes_append, hn, nodes_leaf]
    simp [nodes, TreeForm.rest, isPunct, isLeaf]
  · rw [List.cons_append, named, one _ (by simp [isPunct, isLeaf])]
    change [Sx.tagged "record" (joined [spell a.tok] :: nodes (js ++ [L (.punct .dotDot) d,
      L (.punct .rbrace) c]) ++ TreeForm.rest (js ++ [L (.punct .dotDot) d,
      L (.punct .rbrace) c]))] = _
    rw [rest_eq hd, joined_one, nodes_append, hn, nodes_leaf, nodes_leaf]
    simp [nodes, TreeForm.rest, isPunct, isLeaf]
  · change [Sx.tagged "record" (.atom ['_'] :: nodes (js ++ [L (.punct .rbrace) c])
      ++ TreeForm.rest (L (.punct .lbrace) b :: js ++ [L (.punct .rbrace) c]))] = _
    rw [rest_eq (by simpa [isPunct, isLeaf] using hd), nodes_append, hn, nodes_leaf]
    simp [nodes, TreeForm.rest, isPunct, isLeaf]
  · change [Sx.tagged "list" (nodes (is ++ [L (.punct .rbracket) c])
      ++ TreeForm.rest (L (.punct .lbracket) b :: is ++ [L (.punct .rbracket) c]))] = _
    rw [rest_eq (by simpa [isPunct, isLeaf] using hd'), nodes_append, hn', nodes_leaf]
    simp [nodes, TreeForm.rest, isPunct, isLeaf]
  · change [Sx.tagged "list" (nodes (is ++ [L (.punct .dotDot) d, L .lower e,
      L (.punct .rbracket) c]) ++ TreeForm.rest (L (.punct .lbracket) b :: is
      ++ [L (.punct .dotDot) d, L .lower e, L (.punct .rbracket) c]))] = _
    rw [rest_eq (by simpa [isPunct, isLeaf] using hd'), nodes_append, hn', nodes_leaf, nodes_leaf,
      nodes_leaf]
    simp [nodes, TreeForm.rest, isPunct, isLeaf]
  · change [TreeForm.pattern ks] = _
    unfold TreeForm.pattern
    rw [ho.nodes]
    match zs, hz with
    | _ :: _ :: _, _ => rfl

end Stilt.Grammar.Items
