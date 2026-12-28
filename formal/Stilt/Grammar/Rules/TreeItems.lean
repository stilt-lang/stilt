import Stilt.Grammar.Rules.TreeDecls

/-!
# The tree form's tables, row by row: impls, macros, items and files

The rest of the rows of syntax.tree-form.declarations: what holds the declarations of
`Stilt.Grammar.Rules.TreeDecls`, or stands around them.
-/

namespace Stilt.Grammar.Items

open Stilt.Lexical TreeForm

variable {line : Text → Sx} {x y z : Sx} {xs : List Sx} {is : List Item} {a b c d e f g : Seen}

/-! ## Impls and macros -/

theorem hasWord_append (k : Keyword) (is js : List Item) :
    hasWord k (is ++ js) = (hasWord k is || hasWord k js) := by
  simp [hasWord]

/-- A type or a trait before the brace of an impl. -/
theorem type_eq (k : List Item) : TreeForm.type (L .upper b :: L (.punct .lbrace) c :: k) = At b
    ∧ TreeForm.bound (L .upper b :: L (.punct .lbrace) c :: k) = At b := by
  have hp := path_eq (.one (i := L .upper b) rfl) (rest := L (.punct .lbrace) c :: k)
    (by simp [isPunct, isLeaf])
  simp only [List.cons_append, List.nil_append] at hp
  constructor
  · change (match (path (L .upper b :: L (.punct .lbrace) c :: k)).2 with
      | .leaf (.punct .bang) _ :: rest => Sx.tagged "macro"
        (joined (path (L .upper b :: L (.punct .lbrace) c :: k)).1 :: nodes rest)
      | _ => applied (joined (path (L .upper b :: L (.punct .lbrace) c :: k)).1)
        (path (L .upper b :: L (.punct .lbrace) c :: k)).2 typeArg) = _
    rw [hp, joined_one]
    rfl
  · change applied (joined (path (L .upper b :: L (.punct .lbrace) c :: k)).1)
        (path (L .upper b :: L (.punct .lbrace) c :: k)).2 nodes = _
    rw [hp, joined_one]
    rfl

/-- An inherent impl is `(impl (GENERIC…) T MEMBER…)` and a trait impl
`(impl-trait (GENERIC…) TRAIT T MEMBER…)`, with a `where` clause after `T`
(syntax.tree-form.declarations). -/
theorem impl_rows {ys : List Sx} {js : List Item} (hm : Row .inherentMember [.sep] xs is)
    (hi : Row .implMember [.sep] ys js) (w : Option Sx) :
    treeOf line .item (L (.keyword .impl) a :: L .upper b :: L (.punct .lbrace) c :: is
        ++ [L (.punct .rbrace) d]) = [.tagged "impl" (.list [] :: At b :: xs)]
      ∧ treeOf line .item (L (.keyword .impl) a :: L .upper b :: L (.keyword .for) c :: N .type x
        :: (w.map (N .implWhere)).toList ++ L (.punct .lbrace) c :: js ++ [L (.punct .rbrace) d])
        = [.tagged "impl-trait" (.list [] :: At b :: x :: w.toList ++ ys)]
      ∧ treeOf line .item (L (.keyword .impl) a :: L (.punct .lt) f :: L .upper e :: L .close f
        :: L .upper b :: L (.punct .lt) f :: N .type y :: L .close f :: L (.keyword .for) c
        :: N .type x :: L (.punct .lbrace) c :: js ++ [L (.punct .rbrace) d])
        = [.tagged "impl-trait" (.list [At e] :: .list [At b, y] :: x :: ys)] := by
  have hu := hasWord_nil (hm.not_leaf (t := .keyword .use) (by simp))
  have hu' := hasWord_nil (hi.not_leaf (t := .keyword .use) (by simp))
  have hf := hasWord_nil (hm.not_leaf (t := .keyword .for) (by simp))
  have as_impl (k : List Item) (hk : hasWord .use k = false) :
      treeOf line .item (L (.keyword .impl) a :: k) = [impl (L (.keyword .impl) a :: k)] := by
    have : hasWord .use (L (.keyword .impl) a :: k) = false := hk
    simp only [treeOf, item, this]
    rfl
  have end_of (m : Name) (k : List Item) : of m (k ++ [L (.punct .rbrace) d]) = of m k := by
    rw [of_append]; exact List.append_nil _
  refine ⟨?_, ?_, ?_⟩
  · rw [List.cons_append, as_impl]
    · have h₁ : hasWord .for (L .upper b :: L (.punct .lbrace) c :: is
          ++ [L (.punct .rbrace) d]) = false := by
        rw [hasWord_append]
        exact Bool.or_eq_false_iff.2 ⟨hf, rfl⟩
      change [if hasWord .for (L .upper b :: L (.punct .lbrace) c :: is
          ++ [L (.punct .rbrace) d]) then _ else Sx.tagged "impl" ([.list [],
            TreeForm.type (L .upper b :: L (.punct .lbrace) c :: _)]
          ++ of .implWhere (is ++ [L (.punct .rbrace) d])
          ++ (of .inherentMember (is ++ [L (.punct .rbrace) d])
            ++ of .implMember (is ++ [L (.punct .rbrace) d])))] = _
      rw [h₁, (type_eq _).1, end_of, end_of, end_of, hm.of, hm.of_none (by simp),
        hm.of_none (by simp)]
      simp
    · rw [hasWord_append]
      exact Bool.or_eq_false_iff.2 ⟨hu, rfl⟩
  · have : hasWord .use (L .upper b :: L (.keyword .for) c :: N .type x
        :: (w.map (N .implWhere)).toList ++ L (.punct .lbrace) c :: js
        ++ [L (.punct .rbrace) d]) = false := by
      rw [hasWord_append, hasWord_append]
      refine Bool.or_eq_false_iff.2 ⟨Bool.or_eq_false_iff.2 ⟨by cases w <;> rfl, hu'⟩, rfl⟩
    simp only [List.cons_append] at this ⊢
    rw [as_impl _ this]
    change [Sx.tagged "impl-trait" ([.list [], joined [spell b.tok]]
      ++ (x :: of .type ((w.map (N .implWhere)).toList ++ L (.punct .lbrace) c :: js
        ++ [L (.punct .rbrace) d]))
      ++ of .implWhere ((w.map (N .implWhere)).toList ++ L (.punct .lbrace) c :: js
        ++ [L (.punct .rbrace) d])
      ++ (of .inherentMember ((w.map (N .implWhere)).toList ++ L (.punct .lbrace) c :: js
          ++ [L (.punct .rbrace) d])
        ++ of .implMember ((w.map (N .implWhere)).toList ++ L (.punct .lbrace) c :: js
          ++ [L (.punct .rbrace) d])))] = _
    have ho (m : Name) : of m (L (.punct .lbrace) c :: js) = of m js := rfl
    simp only [end_of, of_append _ (Option.toList _), ho, joined_one]
    rw [hi.of, hi.of_none (by simp), hi.of_none (by simp), hi.of_none (by simp)]
    cases w <;> simp [Items.of]
  · have : hasWord .use (L (.punct .lt) f :: L .upper e :: L .close f :: L .upper b
        :: L (.punct .lt) f :: N .type y :: L .close f :: L (.keyword .for) c :: N .type x
        :: L (.punct .lbrace) c :: js ++ [L (.punct .rbrace) d]) = false := by
      rw [hasWord_append]
      exact Bool.or_eq_false_iff.2 ⟨hu', rfl⟩
    simp only [List.cons_append] at this ⊢
    rw [as_impl _ this]
    change [Sx.tagged "impl-trait" ([.list [At e], .list [joined [spell b.tok], y]]
      ++ (x :: of .type (js ++ [L (.punct .rbrace) d]))
      ++ of .implWhere (js ++ [L (.punct .rbrace) d])
      ++ (of .inherentMember (js ++ [L (.punct .rbrace) d])
        ++ of .implMember (js ++ [L (.punct .rbrace) d])))] = _
    rw [end_of, end_of, end_of, end_of, hi.of, hi.of_none (by simp), hi.of_none (by simp),
      hi.of_none (by simp), joined_one]
    simp

/-- A macro by rules is `(syntax NAME ARM…)`, whose arm is `(arm GROUP BLOCK? (template T…))`, with
its trailing block and each fragment `(frag NAME KIND)`, a repetition `(rep SEP OP M…)`, where `SEP`
is `_` for none, and in a template `(frag x)` (syntax.tree-form.declarations). -/
theorem macro_rule_rows (ha : Row .macroArm [.sep] xs is) :
    treeOf line .syntax (L (.keyword .syntax) a :: L .lower b :: L (.punct .lbrace) c :: is
        ++ [L (.punct .rbrace) d]) = [.tagged "syntax" (At b :: xs)]
      ∧ treeOf line .macroArm [L (.punct .lparen) a, N .matcher x, L (.punct .rparen) b,
          L (.punct .fatArrow) c, N .templateItem y, N .templateItem z]
        = [.tagged "arm" [.tagged "paren" [x], .tagged "template" [y, z]]]
      ∧ treeOf line .macroArm [L (.punct .lparen) a, N .matcher x, L (.punct .rparen) b,
          L (.punct .dollar) d, L .lower e, L (.punct .colon) f, L .lower g,
          L (.punct .fatArrow) c, N .templateItem y]
        = [.tagged "arm" [.tagged "paren" [x], .tagged "frag" [At e, At g], .tagged "template" [y]]]
      ∧ treeOf line .matcher [L (.punct .dollar) a, L .lower b, L (.punct .colon) c, L .lower d]
        = [.tagged "frag" [At b, At d]]
      ∧ treeOf line .templateItem [L (.punct .dollar) a, L .lower b] = [.tagged "frag" [At b]]
      ∧ treeOf line .matcher [L (.punct .dollar) a, L (.punct .lparen) b, N .matcher x,
          L (.punct .rparen) c, L (.punct .comma) d, L (.punct .star) e]
        = [.tagged "rep" [At d, At e, x]]
      ∧ treeOf line .matcher [L (.punct .dollar) a, L (.punct .lparen) b, N .matcher x,
          L (.punct .rparen) c, L (.punct .star) e]
        = [.tagged "rep" [.atom ['_'], At e, x]]
      ∧ treeOf line .matcher [L (.punct .lbracket) a, N .matcher x, N .matcher y,
          L (.punct .rbracket) b] = [.tagged "bracket" [x, y]] := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change [Sx.tagged "syntax" (At b :: nodes (is ++ [L (.punct .rbrace) d]))] = _
  rw [nodes_append, ha.nodes, nodes_leaf]
  simp [nodes]

/-! ## Items and files -/

/-- What stands before a declaration is around its tree: `(pub DECL)`, `(extern FN)`,
`(extern "SYMBOL" FN)`, `(pub (extern FN))`, and `(doc LINE… DECL)` around `pub`
(syntax.tree-form.declarations). -/
theorem item_rows :
    (∀ n ∈ [Name.fn, .typeDecl, .trait, .const, .syntax, .macro, .effect],
        treeOf line .item [N n x] = [x]
          ∧ treeOf line .item [L (.keyword .pub) a, N n x] = [.tagged "pub" [x]]
          ∧ treeOf line .item [L .doc a, L (.keyword .pub) b, N n x]
            = [.tagged "doc" (a.docs.map line ++ [.tagged "pub" [x]])])
      ∧ treeOf line .item [N .test x] = [x]
      ∧ treeOf line .item [L (.keyword .use) a, L .lower b, L (.punct .dot) c, L .upper d]
        = [.tagged "use" [joined [spell b.tok, spell d.tok]]]
      ∧ treeOf line .item [L (.word .meta) e, L (.keyword .use) a, L .lower b, L (.punct .dot) c,
        L .upper d] = [.tagged "meta-use" [joined [spell b.tok, spell d.tok]]]
      ∧ treeOf line .item [L (.keyword .extern) a, L (.keyword .fn) b, L .lower c,
        L (.punct .lparen) d, L (.punct .rparen) e, L (.punct .eq) f, L .str g]
        = [.tagged "extern" [.str (spell g.tok), .tagged "fn" [At c, .list [], .list [],
          .tagged "tuple" [], .tagged "row" []]]]
      ∧ treeOf line .item [L (.keyword .pub) a, L (.keyword .extern) a, L (.keyword .fn) b,
        L .lower c, L (.punct .lparen) d, L (.punct .rparen) e, N .block x]
        = [.tagged "pub" [.tagged "extern" [.tagged "fn" [At c, .list [], .list [],
          .tagged "tuple" [], .tagged "row" [], x]]]] := by
  refine ⟨fun n hn => ?_, rfl, ?_, ?_, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · rfl
  · rfl

/-- A file is `(module HEADER? ITEM…)`, where a header is `(header a.b LIMITS…)`
(syntax.tree-form.declarations). -/
theorem file_rows (hi : Row .item [.sep] xs is) :
    treeOf line .file (is ++ [L .endOfFile a]) = [.tagged "module" xs]
      ∧ treeOf line .file (L (.keyword .module) b :: L .lower c :: L (.punct .dot) d :: L .lower e
        :: L .sep f :: is ++ [L .endOfFile a])
        = [.tagged "module" (.tagged "header" [joined [spell c.tok, spell e.tok]] :: xs)]
      ∧ treeOf line .file (L (.keyword .module) b :: L .lower c :: N .limits x :: L .sep f :: is
        ++ [L .endOfFile a])
        = [.tagged "module" (.tagged "header" [joined [spell c.tok], x] :: xs)] := by
  have hm := hasWord_nil (hi.not_leaf (t := .keyword .module) (by simp))
  have hl := hi.of_none (m := .limits) (by simp)
  have ho := hi.of
  refine ⟨?_, ?_, ?_⟩
  · have : hasWord .module (is ++ [L .endOfFile a]) = false := by
      simp only [hasWord] at hm
      simp [hasWord, hm, isLeaf]
    simp only [treeOf, file]
    rw [this, of_append .item, ho]
    simp [Items.of]
  · have hp := path_eq (.more (a := d) (i := L .lower c) rfl (.one (i := L .lower e) rfl))
      (rest := L .sep f :: (is ++ [L .endOfFile a])) (by simp [isPunct, isLeaf])
    simp only [List.cons_append, List.nil_append] at hp
    change [Sx.tagged "module" (.tagged "header" (joined (path (L .lower c
      :: L (.punct .dot) d :: L .lower e :: L .sep f :: (is ++ [L .endOfFile a]))).1
      :: of .limits (is ++ [L .endOfFile a])) :: of .item (is ++ [L .endOfFile a]))] = _
    rw [hp, of_append, of_append, hl, ho]
    simp [Items.of]
  · have hp := path_eq (.one (i := L .lower c) rfl)
      (rest := N .limits x :: L .sep f :: (is ++ [L .endOfFile a])) (by simp [isPunct, isLeaf])
    simp only [List.cons_append, List.nil_append] at hp
    change [Sx.tagged "module" (.tagged "header" (joined (path (L .lower c
      :: N .limits x :: L .sep f :: (is ++ [L .endOfFile a]))).1
      :: x :: of .limits (is ++ [L .endOfFile a])) :: of .item (is ++ [L .endOfFile a]))] = _
    rw [hp, of_append, of_append, hl, ho]
    simp [Items.of]

end Stilt.Grammar.Items
