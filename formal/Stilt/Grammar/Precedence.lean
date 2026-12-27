import Stilt.Grammar.Symbols

/-!
# Precedence and associativity

A tree of binary operators is allowed when each operator's operands bind as the
precedence table says. `Allowed.unique` shows that a sequence of operands and
operators has one allowed tree at most, whatever the operands are.
-/

namespace Stilt.Grammar

/-- A tree of binary operators, each with its level and its token. -/
inductive OpTree (ω α : Type) where
  | operand (a : α)
  | bin (l : Level) (op : ω) (a b : OpTree ω α)

/-- How the operators of a level group (expressions.precedence). -/
inductive Grouping where
  | left | right
  /-- An operand is no operator of the same level. -/
  | none
  deriving DecidableEq

namespace Level

/-- How tightly a level binds: `else` the least, `*` the most. -/
def rank (l : Level) : Nat := l.ctorIdx

def grouping : Level → Grouping
  | fallback => .right
  | compare => .none
  | _ => .left

/-- The least level that an operator in the left operand can have. -/
def leftMin (l : Level) : Nat := if l.grouping = .left then l.rank else l.rank + 1

def rightMin (l : Level) : Nat := if l.grouping = .right then l.rank else l.rank + 1

theorem rank_inj {l l' : Level} (h : l.rank = l'.rank) : l = l' := by
  revert h
  cases l <;> cases l' <;> decide

end Level

variable {ω α : Type}

namespace OpTree

/-- `t.Allowed m`: every operator of `t` binds its operands as the table says, and none is looser
than `m`. -/
def Allowed : (m : Nat) → OpTree ω α → Prop
  | _, operand _ => True
  | m, bin l _ a b => m ≤ l.rank ∧ a.Allowed l.leftMin ∧ b.Allowed l.rightMin

/-- The operands and the operators of a tree, as they are written. -/
def flat : OpTree ω α → List (α ⊕ (Level × ω))
  | operand a => [.inl a]
  | bin l op a b => a.flat ++ .inr (l, op) :: b.flat

theorem Allowed.mono {t : OpTree ω α} {m m' : Nat} (h : t.Allowed m) (hm : m' ≤ m) :
    t.Allowed m' := by
  cases t with
  | operand a => trivial
  | bin l op a b => exact ⟨Nat.le_trans hm h.1, h.2⟩

theorem Allowed.rank_le {t : OpTree ω α} {m : Nat} (h : t.Allowed m) {l : Level} {op : ω}
    (hop : .inr (l, op) ∈ t.flat) : m ≤ l.rank := by
  induction t generalizing m with
  | operand a => simp [flat] at hop
  | bin l' op' a b iha ihb =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    simp only [flat, List.mem_append, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq] at hop
    have hl : l'.rank ≤ l'.leftMin := by unfold Level.leftMin; split <;> omega
    have hr : l'.rank ≤ l'.rightMin := by unfold Level.rightMin; split <;> omega
    rcases hop with hop | ⟨rfl, _⟩ | hop
    · have := iha h₂ hop
      omega
    · exact h₁
    · have := ihb h₃ hop
      omega

/-- An operator can't be in the left operand of another that is in its own right operand. -/
theorem not_crossed {l l' : Level} (h : l'.leftMin ≤ l.rank) (h' : l.rightMin ≤ l'.rank) :
    False := by
  have h₁ : l'.rank ≤ l'.leftMin := by unfold Level.leftMin; split <;> omega
  have h₂ : l.rank ≤ l.rightMin := by unfold Level.rightMin; split <;> omega
  have he : l = l' := Level.rank_inj (by omega)
  subst he
  unfold Level.leftMin at h
  unfold Level.rightMin at h'
  split at h
  · rename_i hl
    simp only [hl, reduceCtorEq, ite_false] at h'
    omega
  · omega

/-- Two allowed trees with the same operands and operators, in the same order, are the same: the
table says how every expression groups (syntax.operator-precedence, expressions.precedence). -/
theorem Allowed.unique {t t' : OpTree ω α} {m m' : Nat} (h : t.Allowed m) (h' : t'.Allowed m')
    (hf : t.flat = t'.flat) : t = t' := by
  induction t generalizing t' m m' with
  | operand a =>
    cases t' with
    | operand a' =>
      simp only [flat, List.cons.injEq, Sum.inl.injEq, and_true] at hf
      rw [hf]
    | bin l op a' b' =>
      have := congrArg List.length hf
      simp only [flat, List.length_append, List.length_cons, List.length_nil] at this
      have : a'.flat = [] := List.length_eq_zero_iff.1 (by omega)
      cases a' <;> simp [flat] at this
  | bin l op a b iha ihb =>
    cases t' with
    | operand a' =>
      have := congrArg List.length hf
      simp only [flat, List.length_append, List.length_cons, List.length_nil] at this
      have : a.flat = [] := List.length_eq_zero_iff.1 (by omega)
      cases a <;> simp [flat] at this
    | bin l' op' a' b' =>
      obtain ⟨_, h₂, h₃⟩ := h
      obtain ⟨_, h₂', h₃'⟩ := h'
      simp only [flat] at hf
      rcases List.append_eq_append_iff.1 hf with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
      · cases z with
        | nil =>
          simp only [List.append_nil, List.nil_append, List.cons.injEq, Sum.inr.injEq,
            Prod.mk.injEq] at hz hz'
          obtain ⟨⟨rfl, rfl⟩, hb⟩ := hz'
          rw [iha h₂ h₂' hz.symm, ihb h₃ h₃' hb]
        | cons c z =>
          simp only [List.cons_append, List.cons.injEq] at hz'
          obtain ⟨rfl, hb⟩ := hz'
          exact (not_crossed (h₂'.rank_le (op := op) (by simp [hz]))
            (h₃.rank_le (op := op') (by simp [hb]))).elim
      · cases z with
        | nil =>
          simp only [List.append_nil, List.nil_append, List.cons.injEq, Sum.inr.injEq,
            Prod.mk.injEq] at hz hz'
          obtain ⟨⟨rfl, rfl⟩, hb⟩ := hz'
          rw [iha h₂ h₂' hz, ihb h₃ h₃' hb.symm]
        | cons c z =>
          simp only [List.cons_append, List.cons.injEq] at hz'
          obtain ⟨rfl, hb⟩ := hz'
          exact (not_crossed (h₂.rank_le (op := op') (by simp [hz]))
            (h₃'.rank_le (op := op) (by simp [hb]))).elim

end OpTree

end Stilt.Grammar
