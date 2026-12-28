import Stilt.Grammar.Rules.TreeTypes

/-!
# The tree form's tables, row by row: declarations

The rows of syntax.tree-form.declarations, as `Stilt.Grammar.Rules.Trees` has those of expressions.
-/

namespace Stilt.Grammar.Items

open Stilt.Lexical TreeForm

variable {line : Text → Sx} {x y z : Sx} {xs : List Sx} {is : List Item} {a b c d e f g : Seen}

/-! ## What a list doesn't hold -/

def isNode (m : Name) : Item → Bool
  | .node n _ => n = m
  | .leaf _ _ => false

theorem of_nil {m : Name} (h : ∀ i ∈ is, isNode m i = false) : of m is = [] := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi := h i List.mem_cons_self
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [Items.of] at this
    cases i with
    | leaf => simpa [Items.of] using this
    | node n _ => simpa [Items.of, this] using fun e => absurd hi (by simp [isNode, e])

theorem of_append (m : Name) (is js : List Item) : of m (is ++ js) = of m is ++ of m js := by
  simp [Items.of]

theorem has_nil {p : Punct} (h : ∀ i ∈ is, isPunct p i = false) : has p is = false := by
  simpa [has] using h

theorem has_append (p : Punct) (is js : List Item) : has p (is ++ js) = (has p is || has p js) := by
  simp [has]

theorem hasWord_nil {k : Keyword} (h : ∀ i ∈ is, isLeaf (.keyword k) i = false) :
    hasWord k is = false := by
  simpa [hasWord] using h

theorem drop_to {t : Term} {k r : List Item} (hk : ∀ i ∈ k, isLeaf t i = false) :
    (k ++ r).dropWhile (!isLeaf t ·) = r.dropWhile (!isLeaf t ·) :=
  List.dropWhile_append_of_pos (by simpa using hk)

/-! ## Functions -/

/-- A parameter: `(x T)`, `(inout x T)`, `(escaping x T)`, `self`, `(inout self)`, `(self T)` or
`(inout self T)`. -/
inductive FnParam : List Item → Sx → Prop where
  | plain {a b : Seen} {x : Sx} :
      FnParam [L .lower a, L (.punct .colon) b, N .type x] (.list [At a, x])
  | inout {a b c : Seen} {x : Sx} : FnParam [L (.keyword .inout) c, L .lower a,
      L (.punct .colon) b, N .type x] (.tagged "inout" [At a, x])
  | escaping {a b c : Seen} {x : Sx} : FnParam [L (.word .escaping) c, L .lower a,
      L (.punct .colon) b, N .fnType x] (.tagged "escaping" [At a, x])
  | self {a : Seen} : FnParam [L (.keyword .self) a] (.atom Keyword.self.text)
  | inoutSelf {a b : Seen} : FnParam [L (.keyword .inout) b, L (.keyword .self) a]
      (.tagged "inout" [.atom Keyword.self.text])
  | selfType {a b : Seen} {x : Sx} : FnParam [L (.keyword .self) a, L (.punct .colon) b, N .type x]
      (.list [.atom Keyword.self.text, x])
  | inoutSelfType {a b c : Seen} {x : Sx} : FnParam [L (.keyword .inout) c, L (.keyword .self) a,
      L (.punct .colon) b, N .type x] (.tagged "inout" [.atom Keyword.self.text, x])

theorem FnParam.spec (p : List Item) (x : Sx) (h : FnParam p x) : Part p ∧ param p = [x] := by
  cases h <;> exact ⟨⟨by simp, by simp [isPunct, isLeaf]⟩, rfl⟩

/-- What may come after a function's parameters: a result, `inout` or not, a row, a `where` clause,
limits, and a block, `= ?` or nothing. -/
def afterParams (s : Term → Seen) (r : Option (Bool × Sx)) (w : Option Sx) (c l : Option Sx)
    (body : Option (Option Sx)) : List Item :=
  (match r with
    | none => []
    | some (false, t) => [L (.punct .arrow) (s .sep), N .type t]
    | some (true, t) => [L (.punct .arrow) (s .sep), L (.keyword .inout) (s .sep), N .type t])
    ++ (match w with | none => [] | some w => [L (.punct .slash) (s .sep), N .row w])
    ++ (match c with | none => [] | some c => [N .whereClause c])
    ++ (match l with | none => [] | some l => [N .limits l])
    ++ match body with
      | none => []
      | some none => [L (.punct .eq) (s .sep), L (.punct .question) (s .sep)]
      | some (some b) => [N .block b]

/-- What is read after the parameters. -/
theorem afterParams_eq (s : Term → Seen) (r : Option (Bool × Sx)) (w c l : Option Sx)
    (body : Option (Option Sx)) :
    result (afterParams s r w c l body) = (match r with
        | none => .tagged "tuple" [] | some (false, t) => t | some (true, t) => .tagged "inout" [t])
      ∧ TreeForm.row (afterParams s r w c l body) = w.getD (.tagged "row" [])
      ∧ of .whereClause (afterParams s r w c l body) = c.toList
      ∧ of .limits (afterParams s r w c l body) = l.toList
      ∧ of .generics (afterParams s r w c l body) = []
      ∧ of .block (afterParams s r w c l body)
          ++ (if has .question (afterParams s r w c l body) then [.atom ['?']] else [])
        = match body with | none => [] | some none => [.atom ['?']] | some (some b) => [b] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rcases r with _ | ⟨_ | _, _⟩ <;> cases w <;> cases c <;> cases l <;>
      rcases body with _ | _ | _ <;> rfl

/-- A function is `(fn NAME (GENERIC…) (PARAM…) RETURN ROW WHERE? LIMITS? BODY)`, where `RETURN` is
its type, `(inout T)` for a projection, or `(tuple)` when it isn't written, `ROW` is `(row)` when it
isn't, and `BODY` is a block, `?`, or absent (syntax.tree-form.declarations,
syntax.tree-form.normalizations). -/
theorem function_row (hp : Elems FnParam xs is) (s : Term → Seen) (r : Option (Bool × Sx))
    (w c l : Option Sx) (body : Option (Option Sx)) (gs : Option Sx) :
    treeOf line .fn (L (.keyword .fn) a :: L .lower b :: (gs.map (N .generics)).toList
        ++ L (.punct .lparen) d :: is ++ L (.punct .rparen) e :: afterParams s r w c l body)
      = [.tagged "fn" ([At b, gs.getD (.list []), .list xs,
          (match r with
            | none => .tagged "tuple" []
            | some (false, t) => t
            | some (true, t) => .tagged "inout" [t]),
          w.getD (.tagged "row" [])] ++ c.toList ++ l.toList
          ++ match body with
            | none => []
            | some none => [.atom ['?']]
            | some (some b) => [b])] := by
  have hg := group_eq (rest := afterParams s r w c l body) (o := L (.punct .lparen) d)
    (hp.all (q := isPunct .rparen) (fun p x h => by cases h <;> simp [isPunct, isLeaf])
      fun _ => rfl) (c := L (.punct .rparen) e) rfl
  have ht := hp.trees FnParam.spec
  have hn : of .generics is = [] := of_nil (hp.all (q := isNode .generics)
    (fun p x h => by cases h <;> simp [isNode]) fun _ => rfl)
  obtain ⟨h₁, h₂, h₃, h₄, hr, h₅⟩ := afterParams_eq s r w c l body
  have hf : ∀ k, function "fn" (L (.keyword .fn) a :: L .lower b :: ((gs.map (N .generics)).toList
      ++ L (.punct .lparen) d :: k)) = .tagged "fn" ([At b,
        (gs.toList ++ of .generics k).head?.getD (.list []),
        .list ((parts (group (isPunct .rparen) (L (.punct .lparen) d :: k)).1).flatMap param),
        result (group (isPunct .rparen) (L (.punct .lparen) d :: k)).2,
        TreeForm.row (group (isPunct .rparen) (L (.punct .lparen) d :: k)).2]
      ++ of .whereClause (group (isPunct .rparen) (L (.punct .lparen) d :: k)).2
      ++ of .limits (group (isPunct .rparen) (L (.punct .lparen) d :: k)).2
      ++ of .block (group (isPunct .rparen) (L (.punct .lparen) d :: k)).2
      ++ if has .question (group (isPunct .rparen) (L (.punct .lparen) d :: k)).2
        then [.atom ['?']] else []) := by
    intro k
    cases gs <;> rfl
  have hl : of .generics (is ++ L (.punct .rparen) e :: afterParams s r w c l body) = [] := by
    rw [of_append, hn]
    exact hr
  simp only [treeOf, List.cons_append, List.append_assoc] at hg ⊢
  rw [hf, hg, ht, hl, h₁, h₂, h₃, h₄, List.append_assoc _ (of .block _), h₅]
  cases gs <;> simp

/-- A generic is `T`, `(T BOUND…)`, `(.. T)` or `(.. T BOUND…)`, a row variable `e`, or `(value n
T)`, and a bound is its path, `(PATH T…)`, or a record type (syntax.tree-form.declarations). -/
theorem generic_rows (hb : Row .bound [.punct .plus] (x :: xs) is) :
    treeOf line .generic [L .upper a] = [At a]
      ∧ treeOf line .generic (L .upper a :: L (.punct .colon) b :: is) = [.list (At a :: x :: xs)]
      ∧ treeOf line .generic [L (.punct .dotDot) c, L .upper a] = [.tagged ".." [At a]]
      ∧ treeOf line .generic (L (.punct .dotDot) c :: L .upper a :: L (.punct .colon) b :: is)
        = [.tagged ".." (At a :: x :: xs)]
      ∧ treeOf line .generic [L .lower a] = [At a]
      ∧ treeOf line .generic [L .lower a, L (.punct .colon) b, N .type y]
        = [.tagged "value" [At a, y]]
      ∧ treeOf line .bound [L .upper a] = [joined [spell a.tok]]
      ∧ treeOf line .bound [L .upper a, L (.punct .lt) b, N .type y, L .close c]
        = [.list [joined [spell a.tok], y]]
      ∧ treeOf line .bound [L (.punct .lbrace) a, N .field y, L (.punct .rbrace) b]
        = [.tagged "record-type" [y]] := by
  have ho := hb.of
  have ht := hb.of_none (m := .type) (by simp)
  have hd := has_nil (hb.not_leaf (t := .punct .dotDot) (by simp))
  have key (k : List Item) (hk : ∀ out, k ++ is ≠ [.node .generic out])
      (h₁ : of .type k = []) (h₂ : of .bound k = []) : generic (k ++ is)
      = if has .dotDot k then [.tagged ".." (name (k ++ is) :: x :: xs)]
        else [.list (name (k ++ is) :: x :: xs)] := by
    unfold generic
    split
    · rename_i out h
      exact absurd h (hk out)
    · have h₃ : has .dotDot (k ++ is) = has .dotDot k := by
        simp only [has, List.any_append] at hd ⊢
        rw [hd, Bool.or_false]
      simp only [first?, of_append, h₁, h₂, ht, ho, List.nil_append, List.head?_nil, h₃]
      rfl
  refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact key [L .upper a, L (.punct .colon) b] (by simp) rfl rfl
  · exact key [L (.punct .dotDot) c, L .upper a, L (.punct .colon) b] (by simp) rfl rfl

/-! ## Declarations -/

/-- A record type is `(type NAME (TYPE_PARAM…) (record (FIELD T)…))` and one with variants `(type
NAME (TYPE_PARAM…) (variants VARIANT…))`, where a variant is `Name` or `(Name PAYLOAD…)` and a
payload `T` or `(name T)` (syntax.tree-form.declarations). -/
theorem type_decl_rows {ys zs : List Sx} {js ks : List Item}
    (hf : Row .field [.punct .comma] xs is) (hv : Row .variant [.punct .pipe] ys js)
    (hp : Row .payload [.punct .comma] zs ks) :
    treeOf line .typeDecl (L (.keyword .type) a :: L .upper b :: L (.punct .eq) c
        :: L (.punct .lbrace) d :: is ++ [L (.punct .rbrace) e])
        = [.tagged "type" [At b, .list [], .tagged "record" xs]]
      ∧ treeOf line .typeDecl (L (.keyword .type) a :: L .upper b :: L (.punct .eq) c :: js)
        = [.tagged "type" [At b, .list [], .tagged "variants" ys]]
      ∧ treeOf line .typeDecl [L (.keyword .type) a, L .upper b, L (.punct .lt) f, L .upper c,
          L (.punct .comma) f, L (.punct .dotDot) f, L .upper d, L (.punct .comma) f, L .lower e,
          L (.punct .colon) f, N .type x, L .close f, L (.punct .eq) f, L (.punct .question) f]
        = [.tagged "type" [At b, .list [At c, .tagged ".." [At d], .tagged "value" [At e, x]],
          .atom ['?']]]
      ∧ treeOf line .field [L .lower a, L (.punct .colon) b, N .type x] = [.list [At a, x]]
      ∧ treeOf line .variant [L .upper a] = [At a]
      ∧ treeOf line .variant (L .upper a :: L (.punct .lparen) b :: ks ++ [L (.punct .rparen) c])
        = [.list (At a :: zs)]
      ∧ treeOf line .payload [N .type x] = [x]
      ∧ treeOf line .payload [L .lowerColon a, L (.punct .colon) b, N .type x]
        = [.list [At a, x]] := by
  have hq := has_nil (hf.not_leaf (t := .punct .question) (by simp))
  have hq' := has_nil (hv.not_leaf (t := .punct .question) (by simp))
  have hb := has_nil (hv.not_leaf (t := .punct .lbrace) (by simp))
  have hl : isPunct .lt = isLeaf (.punct .lt) := rfl
  have ha : ∀ k : List Item, afterLeaf (.punct .eq) (L (.keyword .type) a :: L .upper b
      :: L (.punct .eq) c :: k) = k := fun _ => rfl
  have none_of (k : List Item) (hk : ∀ i ∈ k, isPunct .lt i = false) :
      (generics (k.dropWhile (!isPunct .lt ·))).1 = none := by
    have := drop_to (r := []) hk
    rw [List.append_nil] at this
    rw [hl, this]
    rfl
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · have hc := hf.not_leaf (t := .punct .lt) (by simp)
    have hg := none_of (L (.keyword .type) a :: L .upper b :: L (.punct .eq) c
      :: (L (.punct .lbrace) d :: is ++ [L (.punct .rbrace) e])) (by
        intro i hi
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | hi | rfl
        iterate 4 rfl
        · exact hc i hi
        · rfl)
    have hq : has .question (L (.punct .lbrace) d :: is ++ [L (.punct .rbrace) e]) = false := by
      rw [has_append]
      exact Bool.or_eq_false_iff.2 ⟨hq, rfl⟩
    change [Sx.tagged "type" [At b, .list ((generics ((L (.keyword .type) a :: L .upper b
      :: L (.punct .eq) c :: (L (.punct .lbrace) d :: is ++ [L (.punct .rbrace) e])).dropWhile
        (!isPunct .lt ·))).1.getD []),
      if has .question (L (.punct .lbrace) d :: is ++ [L (.punct .rbrace) e]) then .atom ['?']
      else .tagged "record" (nodes (is ++ [L (.punct .rbrace) e]))]] = _
    rw [hg, hq, nodes_append, hf.nodes]
    simp [nodes]
  · have hg := none_of (L (.keyword .type) a :: L .upper b :: L (.punct .eq) c :: js)
      (by simpa [isPunct, isLeaf] using hv.not_leaf (t := .punct .lt) (by simp))
    simp only [treeOf, typeDecl]
    rw [hg, ha, hq', hb, hv.nodes]
    rfl
  · change [Sx.list (At a :: nodes (ks ++ [L (.punct .rparen) c]))] = _
    rw [nodes_append, hp.nodes, nodes_leaf]
    simp [nodes]

/-- The other declarations: a constant, a trait's, a test, a `use` and a `meta use`, an operation, a
clause of limits and a `where` clause (syntax.tree-form.declarations). -/
theorem declaration_rows {ys : List Sx} {js : List Item}
    (hm : Row .traitMember [.sep] xs is) (ho : Row .operation [.sep] ys js) :
    treeOf line .const [L (.keyword .const) a, L .upper b, L (.punct .colon) c, N .type x,
        L (.punct .eq) d, E false y] = [.tagged "const" [At b, x, y]]
      ∧ treeOf line .test [L (.keyword .test) a, L .str b, N .block x]
        = [.tagged "test" [.str (spell b.tok), x]]
      ∧ treeOf line .trait (L (.keyword .trait) a :: L .upper b :: L (.punct .lbrace) c :: is
        ++ [L (.punct .rbrace) d]) = [.tagged "trait" (At b :: xs)]
      ∧ treeOf line .trait (L (.keyword .trait) a :: L .upper b :: L (.punct .lt) e :: L .upper f
        :: L .close g :: L (.punct .lbrace) c :: is ++ [L (.punct .rbrace) d])
        = [.tagged "trait" (At b :: .tagged "params" [At f] :: xs)]
      ∧ treeOf line .effect (L (.keyword .effect) a :: L .upper b :: L (.punct .lbrace) c :: js
        ++ [L (.punct .rbrace) d]) = [.tagged "effect" (At b :: ys)]
      ∧ treeOf line .traitMember [L (.keyword .const) a, L .upper b, L (.punct .colon) c, N .type x]
        = [.tagged "const" [At b, x]]
      ∧ treeOf line .operation [L (.keyword .fn) a, L .lower b, L (.punct .lparen) c,
        L .lower d, L (.punct .colon) e, N .type x, L (.punct .rparen) f]
        = [.tagged "op" [At b, .list [.list [At d, x]], .tagged "tuple" [], .tagged "row" []]]
      ∧ (∀ v w, treeOf line .limits [L (.word .without) a, L (.word v) b, L (.punct .comma) c,
        L (.word w) d] = [.tagged "without" [At b, At d]])
      ∧ treeOf line .whereClause [L (.keyword .where) a, N .whereBound x, L (.punct .comma) b,
        N .nextBound y] = [.tagged "where" [x, y]]
      ∧ treeOf line .whereBound [L .upper a, L (.punct .colon) b, N .bound x]
        = [.list [joined [spell a.tok], x]] := by
  have ht {j : Item} (hj : isLeaf (.punct .lt) j = false) :
      (is ++ [j]).dropWhile (!isPunct .lt ·) = [] := by
    have := drop_to (r := [j]) (hm.not_leaf (t := .punct .lt) (by simp))
    exact this.trans (by simp [hj])
  have hs {j : Item} (hj : isLeaf (.punct .lt) j = false) :
      (js ++ [j]).dropWhile (!isPunct .lt ·) = [] := by
    have := drop_to (r := [j]) (ho.not_leaf (t := .punct .lt) (by simp))
    exact this.trans (by simp [hj])
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  · change [Sx.tagged "trait" (At b :: (match generics ((is ++ [L (.punct .rbrace) d]).dropWhile
      (!isPunct .lt ·)) with | (some ps, _) => [.tagged "params" ps] | _ => [])
      ++ of .traitMember (is ++ [L (.punct .rbrace) d]))] = _
    rw [ht rfl, of_append, hm.of]
    simp [generics, Items.of]
  · change [Sx.tagged "trait" (At b :: .tagged "params" [At f]
      :: of .traitMember (is ++ [L (.punct .rbrace) d]))] = _
    rw [of_append, hm.of]
    simp [Items.of]
  · change [Sx.tagged "effect" (At b :: (match generics ((js ++ [L (.punct .rbrace) d]).dropWhile
      (!isPunct .lt ·)) with | (some ps, _) => [.tagged "params" ps] | _ => [])
      ++ of .operation (js ++ [L (.punct .rbrace) d]))] = _
    rw [hs rfl, of_append, ho.of]
    simp [generics, Items.of]

end Stilt.Grammar.Items
