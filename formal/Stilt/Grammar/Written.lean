import Stilt.Grammar.ClassSets
import Stilt.Grammar.Operators

/-!
# Every expression that the precedence table allows is written

`opTree_allowed` says that the parser's trees are among those that the table allows.
`allowed_written` is the other half: for every tree of operators that the table allows, whatever its
operands, the productions generate its text with that tree. So the levels of `expr` are the
table, and leave nothing out of it.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The classes of the last token of each operator of a level: `>>` has two halves. -/
def Level.last : Level → List Class
  | .shift => [.punct .shl, .secondHalf]
  | l => l.operators

/-- The tokens of an operator, given its last. -/
def opTokens (a : Seen) : List Seen :=
  if a.class_ = .secondHalf then [{ a with class_ := .firstHalf }, a] else [a]

/-- The tokens of a tree of operators. -/
def exprTokens : OpTree Seen (Forest Term Name Seen) → List Seen
  | .operand f => f.yield
  | .bin _ a x y => exprTokens x ++ (opTokens a ++ exprTokens y)

/-- Each operand is one that the productions generate, a `unary`, and each operator is of its
level. -/
def Operated (hd : Bool) : OpTree Seen (Forest Term Name Seen) → Prop
  | .operand f => ∃ k, f = .node (.unary hd) k .nil ∧ grammar.Derives Seen.index f
  | .bin l a x y => a.class_ ∈ l.last ∧ Operated hd x ∧ Operated hd y

/-- `k` is a tree of the production `n` whose operators are those of `t`. -/
def Builds (n : Name) (t : OpTree Seen (Forest Term Name Seen)) (k : Forest Term Name Seen) :
    Prop :=
  (production n).Gen k.syms ∧ grammar.Derives Seen.index k ∧ k.yield = exprTokens t ∧ opTree n k = t

/-! ## Levels -/

/-- The production of a row of the table, from the loosest, and of what is tighter than all. -/
def nameAt (hd : Bool) : Nat → Name
  | 0 => .expr .fallback hd | 1 => .expr .or hd | 2 => .expr .and hd | 3 => .expr .compare hd
  | 4 => .expr .bitOr hd | 5 => .expr .bitXor hd | 6 => .expr .bitAnd hd | 7 => .expr .shift hd
  | 8 => .expr .add hd | 9 => .expr .mul hd | _ => .unary hd

theorem nameAt_rank (l : Level) (hd : Bool) : nameAt hd l.rank = .expr l hd
    ∧ nameAt hd (l.rank + 1) = nextLevel l hd := by cases l <;> exact ⟨rfl, rfl⟩

/-- An operand of a level is a tree of it. -/
theorem lift {l : Level} {hd : Bool} {t : OpTree Seen (Forest Term Name Seen)}
    {k : Forest Term Name Seen} (h : Builds (nextLevel l hd) t k) :
    Builds (.expr l hd) t (.node (nextLevel l hd) k .nil) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, ⟨h₁, h₂, trivial⟩, by simp [Forest.yield, h₃], ?_⟩
  · cases l <;> exact .seq (u := [_]) (.sym _) (Rx.nullable_iff.1 rfl)
  · simp only [opTree, parts, assemble, apply]
    exact h₄

theorem lower {hd : Bool} {t : OpTree Seen (Forest Term Name Seen)} : ∀ {m m' : Nat}, m' ≤ m →
    (∃ k, Builds (nameAt hd m) t k) → ∃ k, Builds (nameAt hd m') t k := by
  intro m
  induction m with
  | zero => intro m' hm h; rwa [Nat.le_zero.1 hm]
  | succ m ih =>
    intro m' hm h
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · refine ih (Nat.le_of_lt_succ hm) ?_
      have : (∃ l : Level, l.rank = m) ∨ nameAt hd (m + 1) = nameAt hd m := by
        match m with
        | 0 => exact .inl ⟨.fallback, rfl⟩ | 1 => exact .inl ⟨.or, rfl⟩
        | 2 => exact .inl ⟨.and, rfl⟩ | 3 => exact .inl ⟨.compare, rfl⟩
        | 4 => exact .inl ⟨.bitOr, rfl⟩ | 5 => exact .inl ⟨.bitXor, rfl⟩
        | 6 => exact .inl ⟨.bitAnd, rfl⟩ | 7 => exact .inl ⟨.shift, rfl⟩
        | 8 => exact .inl ⟨.add, rfl⟩ | 9 => exact .inl ⟨.mul, rfl⟩
        | _ + 10 => exact .inr rfl
      rcases this with ⟨l, rfl⟩ | e
      · rw [(nameAt_rank l hd).2] at h
        rw [(nameAt_rank l hd).1]
        obtain ⟨k, hk⟩ := h
        exact ⟨_, lift hk⟩
      · rwa [e] at h
    · exact h

/-! ## Operators -/

/-- What stands between the operands of a level that groups from the left. -/
def opsOf : Level → Side
  | .or => .any [.p .pipePipe] | .and => .any [.p .ampAmp] | .bitOr => .any [.p .pipe]
  | .bitXor => .any [.p .caret] | .bitAnd => .any [.p .amp]
  | .shift => .any [.p .shl, .all [.t .firstHalf, .t .secondHalf]]
  | .add => .any ([.plus, .minus, .plusWrap, .minusWrap].map .p)
  | .mul => .any ([.star, .slash, .percent, .starWrap].map .p)
  | .compare => .any ([.eqEq, .bangEq, .lt, .le, .gt, .ge].map .p)
  | .fallback => .k .else

/-- `o` puts the tokens of the operator `a` before a row of trees. -/
structure Puts (l : Level) (a : Seen) (o : Forest Term Name Seen → Forest Term Name Seen) :
    Prop where
  gen : ∀ {n v r}, (Side.n n).Gen [.node n] → r.syms = .node n :: v →
    ∃ w, (opsOf l).Gen w ∧ (o r).syms = w ++ .node n :: v
  derives : ∀ {r}, grammar.Derives Seen.index r → grammar.Derives Seen.index (o r)
  yield : ∀ r, (o r).yield = opTokens a ++ r.yield
  apply : ∀ acc n k r, apply l acc (parts (o (.node n k r)))
    = apply l (.bin l a acc (assemble n k (parts k))) (parts r)

theorem gen_any {ps : List Punct} {p : Punct} (h : p ∈ ps) :
    (Side.any (ps.map Side.p)).Gen [.term (.punct p)] := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    cases ps with
    | nil => rw [List.mem_singleton.1 h]; exact .sym _
    | cons q' ps =>
      rcases List.mem_cons.1 h with rfl | h
      · exact .left (.sym _)
      · exact .right (ih h)

theorem puts {l : Level} {a : Seen} (h : a.class_ ∈ l.last) : ∃ o, Puts l a o := by
  -- An operator of one token.
  have one : ∀ t : Term, a.class_ ∈ t.classes → a.class_ ≠ .secondHalf →
      (opsOf l).Gen [.term t] → ∃ o, Puts l a o := fun t ht hs hg =>
    ⟨.leaf t a, fun _ e => ⟨_, hg, by simp [Forest.syms, e]⟩, fun hr => ⟨mem_classes.2 ht, hr⟩,
      fun r => by simp [opTokens, hs, Forest.yield], fun _ _ _ _ => rfl⟩
  have puncts : ∀ ps : List Punct, (∀ p ∈ ps, .punct p ∈ (Term.punct p).classes) →
      opsOf l = .any (ps.map .p) → a.class_ ∈ ps.map .punct → ∃ o, Puts l a o := by
    intro ps hps e hm
    obtain ⟨p, hp, hc⟩ := List.mem_map.1 hm
    exact one (.punct p) (hc ▸ hps p hp) (by rw [← hc]; nofun) (e ▸ gen_any hp)
  cases l with
  | shift =>
    rcases List.mem_cons.1 h with h | h
    · exact one (.punct .shl) (by rw [h]; decide) (by rw [h]; nofun) (.left (.sym _))
    · have h := List.mem_singleton.1 h
      refine ⟨fun r => .leaf .firstHalf { a with class_ := .firstHalf } (.leaf .secondHalf a r),
        fun _ e => ⟨[.term .firstHalf, .term .secondHalf],
          .right (.seq (u := [_]) (.sym _) (.sym _)), by simp [Forest.syms, e]⟩,
        fun hr => ⟨mem_classes.2 (List.mem_singleton_self _), mem_classes.2 (by rw [h]; decide), hr⟩,
        fun r => by simp [opTokens, h, Forest.yield], fun _ _ _ _ => rfl⟩
  | fallback =>
    have h := List.mem_singleton.1 h
    exact one (.keyword .else) (by rw [h]; decide) (by rw [h]; nofun) (.sym _)
  | or => exact puncts [.pipePipe] (by decide) rfl h
  | and => exact puncts [.ampAmp] (by decide) rfl h
  | bitOr => exact puncts [.pipe] (by decide) rfl h
  | bitXor => exact puncts [.caret] (by decide) rfl h
  | bitAnd => exact puncts [.amp] (by decide) rfl h
  | compare => exact puncts [.eqEq, .bangEq, .lt, .le, .gt, .ge] (by decide) rfl h
  | add => exact puncts [.plus, .minus, .plusWrap, .minusWrap] (by decide) rfl h
  | mul => exact puncts [.star, .slash, .percent, .starWrap] (by decide) rfl h

/-! ## Chains of a level that groups from the left -/

/-- What follows the first operand of a level that groups from the left. -/
def moreOf (l : Level) (hd : Bool) : Side := .many [opsOf l, .n (nextLevel l hd)]

theorem production_left {l : Level} (hl : l.grouping = .left) (hd : Bool) :
    production (.expr l hd) = .all [.n (nextLevel l hd), moreOf l hd] := by
  cases l <;> first | rfl | cases hl

/-- `t` as the start of a row of a level: its first operand `k`, and `c`, which puts the rest of it
before what follows. -/
structure Starts (l : Level) (hd : Bool) (t : OpTree Seen (Forest Term Name Seen))
    (k : Forest Term Name Seen) (c : Forest Term Name Seen → Forest Term Name Seen) : Prop where
  first : (production (nextLevel l hd)).Gen k.syms ∧ grammar.Derives Seen.index k
  gen : ∀ {r}, (moreOf l hd).Gen r.syms → (moreOf l hd).Gen (c r).syms
  derives : ∀ {r}, grammar.Derives Seen.index r → grammar.Derives Seen.index (c r)
  yield : ∀ r, k.yield ++ (c r).yield = exprTokens t ++ r.yield
  apply : ∀ r, apply l (opTree (nextLevel l hd) k) (parts (c r)) = apply l t (parts r)

theorem starts_of_next {l : Level} {hd : Bool} {t : OpTree Seen (Forest Term Name Seen)}
    {k : Forest Term Name Seen} (h : Builds (nextLevel l hd) t k) : Starts l hd t k id :=
  ⟨⟨h.1, h.2.1⟩, id, id, fun r => by simp [h.2.2.1], fun r => by simp [h.2.2.2]⟩

/-- One more operator, with the operand on its right. -/
theorem Starts.more {l : Level} {hd : Bool} {x y : OpTree Seen (Forest Term Name Seen)}
    {k ky : Forest Term Name Seen} {c o : Forest Term Name Seen → Forest Term Name Seen}
    {a : Seen} (hx : Starts l hd x k c) (ho : Puts l a o) (hy : Builds (nextLevel l hd) y ky) :
    Starts l hd (.bin l a x y) k fun r => c (o (.node (nextLevel l hd) ky r)) where
  first := hx.first
  gen := fun {r} hr => hx.gen (by
    obtain ⟨w, hw, e⟩ := ho.gen (r := .node (nextLevel l hd) ky r) (.sym _) rfl
    rw [e, show w ++ .node (nextLevel l hd) :: r.syms = (w ++ [.node (nextLevel l hd)]) ++ r.syms
      by simp]
    exact .more (.seq hw (.sym _)) hr)
  derives := fun hr => hx.derives (ho.derives ⟨hy.1, hy.2.1, hr⟩)
  yield := fun r => by simp [hx.yield, ho.yield, Forest.yield, hy.2.2.1, exprTokens]
  apply := fun r => by
    rw [hx.apply, ho.apply]
    exact congrArg (fun t => Stilt.Grammar.apply l (.bin l a x t) (parts r)) hy.2.2.2

theorem Starts.builds {l : Level} {hd : Bool} {t : OpTree Seen (Forest Term Name Seen)}
    {k : Forest Term Name Seen} {c : Forest Term Name Seen → Forest Term Name Seen}
    (hl : l.grouping = .left) (h : Starts l hd t k c) :
    Builds (.expr l hd) t (.node (nextLevel l hd) k (c .nil)) :=
  ⟨by rw [production_left hl]; exact .seq (u := [_]) (.sym _) (h.gen .none),
    ⟨h.first.1, h.first.2, h.derives trivial⟩, by simpa [Forest.yield] using h.yield .nil,
    h.apply .nil⟩

/-! ## Every allowed tree -/

/-- Two operands of a level that doesn't group from the left. -/
theorem builds_pair {l : Level} {hd : Bool} {n : Name} {a : Seen}
    (hp : production (.expr l hd) = .all [.n (nextLevel l hd), .maybe [opsOf l, .n n]])
    {x y : OpTree Seen (Forest Term Name Seen)} {kx ky : Forest Term Name Seen}
    (ha : a.class_ ∈ l.last) (hx : Builds (nextLevel l hd) x kx) (hy : Builds n y ky) :
    ∃ k, Builds (.expr l hd) (.bin l a x y) k := by
  obtain ⟨o, ho⟩ := puts ha
  obtain ⟨w, hw, e⟩ := ho.gen (r := .node n ky .nil) (.sym _) rfl
  refine ⟨.node (nextLevel l hd) kx (o (.node n ky .nil)), ?_,
    ⟨hx.1, hx.2.1, ho.derives ⟨hy.1, hy.2.1, trivial⟩⟩, ?_, ?_⟩
  · rw [hp]
    refine .seq (u := [_]) (.sym _) ?_
    rw [e]
    exact .left (.seq hw (.sym _))
  · simp [Forest.yield, ho.yield, hx.2.2.1, hy.2.2.1, exprTokens]
  · have h₁ := hx.2.2.2
    have h₂ := hy.2.2.2
    unfold opTree at h₁ h₂ ⊢
    show apply l (assemble (nextLevel l hd) kx (parts kx)) (parts (o (.node n ky .nil))) = _
    rw [ho.apply, h₁, h₂]
    rfl

theorem allowed_builds {hd : Bool} (t : OpTree Seen (Forest Term Name Seen)) (ho : Operated hd t) :
    (∀ m ≤ 10, t.Allowed m → ∃ k, Builds (nameAt hd m) t k)
      ∧ ∀ l : Level, l.grouping = .left → t.Allowed l.rank → ∃ k c, Starts l hd t k c := by
  have rank_le : ∀ l : Level, l.rank + 1 ≤ 10 := by intro l; cases l <;> decide
  -- A tree that the next level allows starts a row alone.
  have alone : ∀ {t : OpTree Seen (Forest Term Name Seen)},
      (∀ m ≤ 10, t.Allowed m → ∃ k, Builds (nameAt hd m) t k) →
      ∀ l : Level, t.Allowed (l.rank + 1) → ∃ k c, Starts l hd t k c := by
    intro t h l ht
    obtain ⟨k, hk⟩ := h _ (rank_le l) ht
    rw [(nameAt_rank l hd).2] at hk
    exact ⟨k, id, starts_of_next hk⟩
  induction t with
  | operand f =>
    have h : ∀ m ≤ 10, (OpTree.operand (ω := Seen) f).Allowed m →
        ∃ k, Builds (nameAt hd m) (.operand f) k := by
      intro m hm _
      obtain ⟨k, rfl, hk⟩ := ho
      exact lower hm ⟨k, hk.1, hk.2.1, by simp [exprTokens, Forest.yield], rfl⟩
    exact ⟨h, fun l _ _ => alone h l trivial⟩
  | bin l' a x y ihx ihy =>
    obtain ⟨ha, hox, hoy⟩ := ho
    have ihx := ihx hox
    have ihy := ihy hoy
    -- The row of the operator's own level.
    have own : l'.grouping = .left → x.Allowed l'.leftMin → y.Allowed l'.rightMin →
        ∃ k c, Starts l' hd (.bin l' a x y) k c := by
      intro hl hx hy
      simp only [Level.leftMin, Level.rightMin, hl, ite_true, reduceCtorEq, ite_false] at hx hy
      obtain ⟨k, c, hk⟩ := ihx.2 l' hl hx
      obtain ⟨o, hop⟩ := puts ha
      obtain ⟨ky, hky⟩ := ihy.1 _ (rank_le l') hy
      rw [(nameAt_rank l' hd).2] at hky
      exact ⟨k, _, hk.more hop hky⟩
    have h : ∀ m ≤ 10, (OpTree.bin l' a x y).Allowed m →
        ∃ k, Builds (nameAt hd m) (.bin l' a x y) k := by
      intro m _ ⟨hm, hx, hy⟩
      refine lower hm ?_
      rw [(nameAt_rank l' hd).1]
      cases hg : l'.grouping with
      | left =>
        obtain ⟨k, c, h⟩ := own hg hx hy
        exact ⟨_, h.builds hg⟩
      | right =>
        obtain rfl : l' = .fallback := by cases l' <;> first | rfl | cases hg
        obtain ⟨kx, hkx⟩ := ihx.1 1 (by decide) hx
        obtain ⟨ky, hky⟩ := ihy.1 0 (by decide) hy
        exact builds_pair rfl ha hkx hky
      | none =>
        obtain rfl : l' = .compare := by cases l' <;> first | rfl | cases hg
        obtain ⟨kx, hkx⟩ := ihx.1 4 (by decide) hx
        obtain ⟨ky, hky⟩ := ihy.1 4 (by decide) hy
        exact builds_pair rfl ha hkx hky
    refine ⟨h, fun l hl ht => ?_⟩
    rcases Nat.lt_or_eq_of_le ht.1 with hlt | he
    · exact alone h l ⟨hlt, ht.2⟩
    · obtain rfl := Level.rank_inj he
      exact own hl ht.2.1 ht.2.2

/-- Every tree of operators that the table allows is that of an expression, written with its
operands and operators in order (expressions.precedence). Where an operand ends with an expression
that could go on, as `try a` does before `+ b`, the text has another tree too, which is the parser's
(expressions.open-ended-forms). -/
theorem allowed_written {l : Level} {hd : Bool} {t : OpTree Seen (Forest Term Name Seen)}
    (h : t.Allowed l.rank) (ho : Operated hd t) :
    ∃ f, IsTree (.expr l hd) (exprTokens t) f ∧ opTree (.expr l hd) f = t := by
  obtain ⟨k, hk⟩ := (allowed_builds t ho).1 l.rank (by cases l <;> decide) h
  rw [(nameAt_rank l hd).1] at hk
  exact ⟨k, ⟨hk.1, hk.2.1, hk.2.2.1⟩, hk.2.2.2⟩

end Stilt.Grammar
