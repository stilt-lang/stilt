import Stilt.Grammar.Precedence
import Stilt.Grammar.Unambiguous

/-!
# The parser's trees follow the precedence table

The productions have a level for each row of the precedence table. `opTree` reads the
tree of an expression as a tree of operators over operands, and `opTree_allowed` shows
that every such tree is the one that the table allows.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- A row of trees, as operands and operators. -/
inductive Part where
  | tree (t : OpTree Seen (Forest Term Name Seen))
  | op (a : Seen)

/-- The operators of a level, applied from the left. The two halves of `>>` are one. -/
def apply (l : Level) : OpTree Seen (Forest Term Name Seen) → List Part →
    OpTree Seen (Forest Term Name Seen)
  | acc, .op a :: .tree t :: rest | acc, .op _ :: .op a :: .tree t :: rest =>
    apply l (.bin l a acc t) rest
  | acc, _ => acc

/-- What a production is: an operand, unless it is a level of the table. -/
def assemble (n : Name) (kids : Forest Term Name Seen) (parts : List Part) :
    OpTree Seen (Forest Term Name Seen) :=
  match n, parts with
  | .expr l _, .tree t :: rest => apply l t rest
  | _, _ => .operand (.node n kids .nil)

/-- The operands and operators of a row of trees. -/
def parts : Forest Term Name Seen → List Part
  | .nil => []
  | .leaf _ a r => .op a :: parts r
  | .node n k r => .tree (assemble n k (parts k)) :: parts r

/-- The tree of operators of an expression. -/
def opTree (n : Name) (kids : Forest Term Name Seen) : OpTree Seen (Forest Term Name Seen) :=
  assemble n kids (parts kids)

/-- What the tree of a production `n` can be. -/
def Fits (n : Name) (t : OpTree Seen (Forest Term Name Seen)) : Prop :=
  match n with
  | .expr l _ => t.Allowed l.rank
  | _ => ∃ f, t = .operand f

theorem Fits.allowed {n : Name} {t : OpTree Seen (Forest Term Name Seen)} (h : Fits n t) {m : Nat}
    (hm : ∀ l h, n = .expr l h → m ≤ l.rank) : t.Allowed m := by
  cases n with
  | expr l hd => exact OpTree.Allowed.mono h (hm l hd rfl)
  | _ => obtain ⟨f, rfl⟩ := h; trivial

/-! ## The words of a level -/

/-- A choice of tokens is one of them. -/
theorem gen_any_tokens {ps : List Punct} (hp : ps ≠ []) {w : List (Sym Term Name)}
    (h : (Side.any (ps.map Side.p)).Gen w) : ∃ p ∈ ps, w = [.term (.punct p)] := by
  induction ps with
  | nil => exact absurd rfl hp
  | cons p ps ih =>
    cases ps with
    | nil => cases h; exact ⟨p, by simp, rfl⟩
    | cons q ps =>
      cases h with
      | left h => cases h; exact ⟨p, by simp, rfl⟩
      | right h =>
        obtain ⟨p', hp', rfl⟩ := ih (by simp) h
        exact ⟨p', by simp_all, rfl⟩

/-- The tokens of an operator: one, or the two halves of `>>`. -/
def IsOp (w : List (Sym Term Name)) : Prop := (∃ t, w = [.term t]) ∨ ∃ t t', w = [.term t, .term t']

/-- The words of a level that groups from the left. -/
inductive Chain (next : Name) : List (Sym Term Name) → Prop where
  | nil : Chain next []
  | cons {o w : List (Sym Term Name)} : IsOp o → Chain next w → Chain next (o ++ .node next :: w)

theorem chain_of_gen {next : Name} {ops : Side} (ho : ∀ w, ops.Gen w → IsOp w)
    {w : List (Sym Term Name)} (h : (Side.many [ops, Side.n next]).Gen w) : Chain next w := by
  unfold Side.many Side.all Side.all at h
  generalize hr : Rx.star (Rx.seq ops (Side.n next)) = r at h
  induction h with
  | none => exact .nil
  | more ha _ _ ih =>
    cases hr
    cases ha with
    | seq hu hv =>
      cases hv
      simpa using Chain.cons (ho _ hu) (ih rfl)
  | _ => cases hr

/-- Applying the operators of a chain keeps the tree allowed. -/
theorem apply_allowed {l : Level} {next : Name} (hl : l.grouping = .left)
    (hn : ∀ t, Fits next t → t.Allowed (l.rank + 1)) {f : Forest Term Name Seen}
    (hc : Chain next f.syms)
    (hk : ∀ t, .tree t ∈ parts f → Fits next t) :
    ∀ acc : OpTree Seen (Forest Term Name Seen), acc.Allowed l.rank →
      (apply l acc (parts f)).Allowed l.rank := by
  generalize hw : f.syms = w at hc
  induction hc generalizing f with
  | nil =>
    intro acc ha
    cases f with
    | nil => exact ha
    | leaf _ _ _ => cases hw
    | node _ _ _ => cases hw
  | @cons o w ho _ ih =>
    intro acc ha
    have step : ∀ (a : Seen) (k r : Forest Term Name Seen), r.syms = w →
        Fits next (assemble next k (parts k)) → (∀ t, .tree t ∈ parts r → Fits next t) →
        (apply l (.bin l a acc (assemble next k (parts k))) (parts r)).Allowed l.rank := by
      intro a k r hr hf hk
      refine ih hk hr _ ⟨Nat.le_refl _, ?_, ?_⟩
      · simpa [Level.leftMin, hl] using ha
      · simpa [Level.rightMin, hl] using hn _ hf
    rcases ho with ⟨t, rfl⟩ | ⟨t, t', rfl⟩
    · cases f with
      | nil => cases hw
      | node _ _ _ => cases hw
      | leaf t a f =>
        cases f with
        | nil => cases hw
        | leaf _ _ _ => cases hw
        | node n k r =>
          simp only [Forest.syms, List.cons_append, List.nil_append, List.cons.injEq,
            Sym.node.injEq] at hw
          obtain ⟨_, rfl, hr⟩ := hw
          exact step a k r hr (hk _ (by simp [parts])) fun t ht => hk t (by simp [parts, ht])
    · cases f with
      | nil => cases hw
      | node _ _ _ => cases hw
      | leaf t a f =>
        cases f with
        | nil => cases hw
        | node _ _ _ => cases hw
        | leaf t' a' f =>
          cases f with
          | nil => cases hw
          | leaf _ _ _ => cases hw
          | node n k r =>
            simp only [Forest.syms, List.cons_append, List.nil_append, List.cons.injEq,
              Sym.node.injEq] at hw
            obtain ⟨_, _, rfl, hr⟩ := hw
            exact step a' k r hr (hk _ (by simp [parts])) fun t ht => hk t (by simp [parts, ht])

/-- The next level's name, and the operators of a level that groups from the left. -/
def nextLevel (l : Level) (head : Bool) : Name :=
  match l with
  | .fallback => .expr .or head | .or => .expr .and head | .and => .expr .compare head
  | .compare => .expr .bitOr head | .bitOr => .expr .bitXor head | .bitXor => .expr .bitAnd head
  | .bitAnd => .expr .shift head | .shift => .expr .add head | .add => .expr .mul head
  | .mul => .unary head

theorem fits_next {l : Level} {hd : Bool} {t : OpTree Seen (Forest Term Name Seen)}
    (h : Fits (nextLevel l hd) t) : t.Allowed (l.rank + 1) := by
  refine h.allowed fun l' h' he => ?_
  cases l <;> simp only [nextLevel, Name.expr.injEq, reduceCtorEq] at he <;>
    (obtain ⟨rfl, _⟩ := he; decide)

theorem isOp_punct (p : Punct) : IsOp [.term (.punct p)] := .inl ⟨_, rfl⟩

/-- Every level is its next level, then operators and operands. -/
theorem level_gen {l : Level} {hd : Bool} {w : List (Sym Term Name)}
    (h : (Side.level l hd).Gen w) : ∃ v, w = .node (nextLevel l hd) :: v ∧
      match l.grouping with
      | .left => Chain (nextLevel l hd) v
      | .none => v = [] ∨ ∃ t, v = [.term t, .node (nextLevel l hd)]
      | .right => v = [] ∨ ∃ t, v = [.term t, .node (.expr l hd)] := by
  have left : ∀ {next : Name} {ops : Side}, (∀ w, ops.Gen w → IsOp w) →
      (Side.all [Side.n next, Side.many [ops, Side.n next]]).Gen w →
      ∃ v, w = .node next :: v ∧ Chain next v := by
    intro next ops ho h
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      exact ⟨_, rfl, chain_of_gen ho h₂⟩
  have puncts : ∀ {ps : List Punct}, ps ≠ [] → ∀ w, (Side.any (ps.map Side.p)).Gen w → IsOp w := by
    intro ps hp w h
    obtain ⟨p, _, rfl⟩ := gen_any_tokens hp h
    exact isOp_punct p
  cases l with
  | fallback =>
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      refine ⟨_, rfl, ?_⟩
      cases h₂ with
      | right h => cases h; exact .inl rfl
      | left h =>
        cases h with
        | seq h₁ h₂ => cases h₁; cases h₂; exact .inr ⟨_, rfl⟩
  | compare =>
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      refine ⟨_, rfl, ?_⟩
      cases h₂ with
      | right h => cases h; exact .inl rfl
      | left h =>
        cases h with
        | seq h₁ h₂ =>
          obtain ⟨p, _, rfl⟩ := gen_any_tokens (by simp) h₁
          cases h₂
          exact .inr ⟨_, rfl⟩
  | shift =>
    refine left (fun w h => ?_) h
    cases h with
    | left h => cases h; exact isOp_punct _
    | right h =>
      cases h with
      | seq h₁ h₂ => cases h₁; cases h₂; exact .inr ⟨_, _, rfl⟩
  | or => exact left (puncts (ps := [.pipePipe]) (by simp)) h
  | and => exact left (puncts (ps := [.ampAmp]) (by simp)) h
  | bitOr => exact left (puncts (ps := [.pipe]) (by simp)) h
  | bitXor => exact left (puncts (ps := [.caret]) (by simp)) h
  | bitAnd => exact left (puncts (ps := [.amp]) (by simp)) h
  | add => exact left (puncts (ps := [.plus, .minus, .plusWrap, .minusWrap]) (by simp)) h
  | mul => exact left (puncts (ps := [.star, .slash, .percent, .starWrap]) (by simp)) h

/-! ## Every expression's tree is allowed -/

theorem chain_nodes {next : Name} {w : List (Sym Term Name)} (h : Chain next w) {n : Name}
    (hn : .node n ∈ w) : n = next := by
  induction h with
  | nil => cases hn
  | cons ho _ ih =>
    rcases ho with ⟨t, rfl⟩ | ⟨t, t', rfl⟩ <;>
      simp only [List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, false_or,
        Sym.node.injEq] at hn <;>
      exact hn.elim id ih

/-- A tree of a level is allowed when those of its operands fit their names. -/
theorem level_allowed {l : Level} {hd : Bool} {r : Forest Term Name Seen}
    {v : List (Sym Term Name)} (hv : r.syms = v)
    (hshape : match l.grouping with
      | .left => Chain (nextLevel l hd) v
      | .none => v = [] ∨ ∃ t, v = [.term t, .node (nextLevel l hd)]
      | .right => v = [] ∨ ∃ t, v = [.term t, .node (.expr l hd)])
    {acc : OpTree Seen (Forest Term Name Seen)} (h₀ : acc.Allowed (l.rank + 1))
    (hall : ∀ t, .tree t ∈ parts r → ∃ n, (n = nextLevel l hd ∨ .node n ∈ v) ∧ Fits n t) :
    (apply l acc (parts r)).Allowed l.rank := by
  have hacc : acc.Allowed l.rank := h₀.mono (by omega)
  have two : ∀ {m : Name}, (∀ t, Fits m t → t.Allowed l.rightMin) → l.leftMin ≤ l.rank + 1 →
      (∀ n, (n = nextLevel l hd ∨ .node n ∈ v) → ∀ t, Fits n t → t.Allowed l.rightMin) →
      (v = [] ∨ ∃ t, v = [.term t, .node m]) → (apply l acc (parts r)).Allowed l.rank := by
    intro m _ hl hfit h
    rcases h with rfl | ⟨t, rfl⟩
    · cases r with
      | nil => exact hacc
      | leaf _ _ _ => cases hv
      | node _ _ _ => cases hv
    · cases r with
      | nil => cases hv
      | node _ _ _ => cases hv
      | leaf t a r =>
        cases r with
        | nil => cases hv
        | leaf _ _ _ => cases hv
        | node n k r =>
          cases r with
          | leaf _ _ _ => cases hv
          | node _ _ _ => cases hv
          | nil =>
            obtain ⟨n', hn', hf⟩ := hall (assemble n k (parts k)) (by simp [parts])
            exact ⟨Nat.le_refl _, h₀.mono hl, hfit n' hn' _ hf⟩
  cases hg : l.grouping with
  | left =>
    rw [hg] at hshape
    refine apply_allowed hg (fun t => fits_next (hd := hd)) (by rw [hv]; exact hshape) ?_ _ hacc
    intro t ht
    obtain ⟨n, hn, hf⟩ := hall t ht
    rcases hn with rfl | hn
    · exact hf
    · rwa [chain_nodes hshape hn] at hf
  | none =>
    rw [hg] at hshape
    have hr : l.rightMin = l.rank + 1 := by simp [Level.rightMin, hg]
    refine two (fun t h => hr ▸ fits_next h) (by simp [Level.leftMin, hg]) ?_ hshape
    intro n hn t hf
    rw [hr]
    rcases hshape with rfl | ⟨u, rfl⟩
    · rcases hn with rfl | hn
      · exact fits_next hf
      · cases hn
    · rcases hn with rfl | hn
      · exact fits_next hf
      · simp only [List.mem_cons, reduceCtorEq, Sym.node.injEq, List.not_mem_nil, or_false,
          false_or] at hn
        subst hn
        exact fits_next hf
  | right =>
    rw [hg] at hshape
    have hr : l.rightMin = l.rank := by simp [Level.rightMin, hg]
    refine two (m := .expr l hd) (fun t h => hr ▸ (show t.Allowed l.rank from h)) (by simp [Level.leftMin, hg]) ?_ hshape
    intro n hn t hf
    rw [hr]
    rcases hshape with rfl | ⟨u, rfl⟩
    · rcases hn with rfl | hn
      · exact (fits_next hf).mono (by omega)
      · cases hn
    · rcases hn with rfl | hn
      · exact (fits_next hf).mono (by omega)
      · simp only [List.mem_cons, reduceCtorEq, Sym.node.injEq, List.not_mem_nil, or_false,
          false_or] at hn
        subst hn
        exact hf

/-- The names at the top of a row of trees, each with what it is assembled into. -/
theorem parts_fit {f : Forest Term Name Seen} (hd : grammar.Derives Seen.index f) :
    (∀ n k r, f = .node n k r → Fits n (opTree n k)) ∧
      ∀ t, .tree t ∈ parts f → ∃ n, .node n ∈ f.syms ∧ Fits n t := by
  induction f with
  | nil => exact ⟨nofun, nofun⟩
  | leaf t a r ih =>
    refine ⟨nofun, fun t h => ?_⟩
    simp only [parts, List.mem_cons, reduceCtorEq, false_or] at h
    obtain ⟨n, hn, hf⟩ := (ih hd.2).2 t h
    exact ⟨n, by simp [Forest.syms, hn], hf⟩
  | node n k r ihk ihr =>
    obtain ⟨hg, hk, hr⟩ := hd
    have main : Fits n (opTree n k) := by
      cases n with
      | expr l hd =>
        obtain ⟨v, hv, hshape⟩ := level_gen hg
        cases k with
        | nil => cases hv
        | leaf _ _ _ => cases hv
        | node m k' r' =>
          simp only [Forest.syms, List.cons.injEq, Sym.node.injEq] at hv
          obtain ⟨rfl, hv⟩ := hv
          have h₀ := (ihk hk).1 _ _ _ rfl
          have hall : ∀ t, .tree t ∈ parts r' → ∃ n, (n = nextLevel l hd ∨ .node n ∈ v) ∧ Fits n t := by
            intro t ht
            obtain ⟨n, hn, hf⟩ := (ihk hk).2 t (by simp [parts, ht])
            exact ⟨n, by simpa [Forest.syms, hv] using hn, hf⟩
          change OpTree.Allowed l.rank (apply l (opTree _ k') (parts r'))
          exact level_allowed hv hshape (fits_next h₀) hall
      | _ => exact ⟨_, rfl⟩
    refine ⟨fun _ _ _ h => (by cases h; exact main), fun t h => ?_⟩
    simp only [parts, List.mem_cons, Part.tree.injEq] at h
    rcases h with rfl | h
    · exact ⟨n, by simp [Forest.syms], main⟩
    · obtain ⟨m, hm, hf⟩ := (ihr hr).2 t h
      exact ⟨m, by simp [Forest.syms, hm], hf⟩

/-- The operators of a parsed expression group as the precedence table says, and in no other way
that it allows: any allowed tree with the same operands and operators is this one
(syntax.operator-precedence, expressions.precedence). -/
theorem opTree_allowed {l : Level} {hd : Bool} {us : List Seen} {f : Forest Term Name Seen}
    (h : IsTree (.expr l hd) us f) : (opTree (.expr l hd) f).Allowed l.rank
      ∧ ∀ t m, OpTree.Allowed m t → t.flat = (opTree (.expr l hd) f).flat →
          t = opTree (.expr l hd) f := by
  have hf := (parts_fit (f := .node (.expr l hd) f .nil) ⟨h.1, h.2.1, trivial⟩).1 _ _ _ rfl
  exact ⟨hf, fun t m ht he => ht.unique hf he⟩

end Stilt.Grammar
