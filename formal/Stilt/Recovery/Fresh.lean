import Stilt.Recovery.Marking

/-!
# Names that an expression doesn't use

A binding that an expression doesn't name changes nothing of what is found in it
(`check_avoids`). So a statement put in front of others, whose binding they don't use, leaves
their diagnostics as they were, which is how the mutation suite plants its mistakes.
-/

namespace Stilt.Recovery

mutual

/-- Whether the variable `x` is written nowhere in an expression. -/
def Src.avoids (x : Name) : Src → Bool
  | .int _ _ | .bool _ _ | .str _ _ | .unit _ | .nil _ => true
  | .var _ y => y ≠ x
  | .field _ e _ | .interp _ e | .raise _ e | .tryE _ e => e.avoids x
  | .add _ a b | .seq _ a b | .letIn _ _ _ a b | .catchE _ a _ b => a.avoids x && b.avoids x
  | .ite _ a b c => a.avoids x && b.avoids x && c.avoids x
  | .call _ _ args => args.avoids x
  | .method _ e _ args => e.avoids x && args.avoids x
  | .matchE _ e arms => e.avoids x && arms.avoids x

def Args.avoids (x : Name) : Args → Bool
  | .nil => true
  | .cons e rest => e.avoids x && rest.avoids x

def Arms.avoids (x : Name) : Arms → Bool
  | .nil => true
  | .cons _ _ _ body rest => body.avoids x && rest.avoids x

end

/-- Two scopes that give every name but `x` the same type. -/
def SameBut (x : Name) (Γ' Γ : Scope) : Prop := ∀ y, y ≠ x → Γ'.lookup y = Γ.lookup y

theorem SameBut.cons {x : Name} {Γ' Γ : Scope} (h : SameBut x Γ' Γ) (y : Name) (t : ETy) :
    SameBut x ((y, t) :: Γ') ((y, t) :: Γ) := by
  intro z hz
  simp only [List.lookup_cons]
  split <;> first | rfl | exact h z hz

theorem SameBut.append {x : Name} {Γ' Γ : Scope} (h : SameBut x Γ' Γ) :
    ∀ l : Scope, SameBut x (l ++ Γ') (l ++ Γ)
  | [] => h
  | (y, t) :: l => (h.append l).cons y t

/-- A new binding of `x` changes the type of no other name. -/
theorem SameBut.bind (x : Name) (t : ETy) (Γ : Scope) : SameBut x ((x, t) :: Γ) Γ := by
  intro y hy
  have : (y == x) = false := by simp [hy]
  simp [List.lookup_cons, this]

mutual

theorem check_avoids (E : Env) {x : Name} : ∀ (e : Src) {Γ' Γ : Scope} (w : Option ETy) (k : Bool),
    SameBut x Γ' Γ → e.avoids x = true → check E Γ' w k e = check E Γ w k e
  | .int _ _, _, _, _, _, _, _ | .bool _ _, _, _, _, _, _, _ | .str _ _, _, _, _, _, _, _
  | .unit _, _, _, _, _, _, _ | .nil _, _, _, _, _, _, _ => rfl
  | .var _ y, _, _, _, _, h, hx => by
    simp only [Src.avoids, decide_eq_true_eq] at hx
    simp only [check, h y hx]
  | .field _ e _, _, _, _, _, h, hx => by
    simp only [Src.avoids] at hx
    simp only [check, check_avoids E e _ _ h hx]
  | .interp _ e, _, _, _, _, h, hx => by
    simp only [Src.avoids] at hx
    simp only [check, check_avoids E e _ _ h hx]
  | .raise _ e, _, _, _, _, h, hx => by
    simp only [Src.avoids] at hx
    simp only [check, check_avoids E e _ _ h hx]
  | .tryE _ e, _, _, _, _, h, hx => by
    simp only [Src.avoids] at hx
    simp only [check, check_avoids E e _ _ h hx]
  | .add _ a b, _, _, _, _, h, hx => by
    simp only [Src.avoids, Bool.and_eq_true] at hx
    simp only [check, check_avoids E a _ _ h hx.1, check_avoids E b _ _ h hx.2]
  | .seq _ a b, _, _, _, _, h, hx => by
    simp only [Src.avoids, Bool.and_eq_true] at hx
    simp only [check, check_avoids E a _ _ h hx.1, check_avoids E b _ _ h hx.2]
  | .letIn _ y _ a b, _, _, _, _, h, hx => by
    simp only [Src.avoids, Bool.and_eq_true] at hx
    simp only [check, check_avoids E a _ _ h hx.1, check_avoids E b _ _ (h.cons y _) hx.2]
  | .catchE _ a y b, _, _, _, _, h, hx => by
    simp only [Src.avoids, Bool.and_eq_true] at hx
    simp only [check, check_avoids E a _ _ h hx.1, check_avoids E b _ _ (h.cons y _) hx.2]
  | .ite _ a b c, _, _, _, _, h, hx => by
    simp only [Src.avoids, Bool.and_eq_true] at hx
    simp only [check, check_avoids E a _ _ h hx.1.1, check_avoids E b _ _ h hx.1.2,
      check_avoids E c _ _ h hx.2]
  | .call _ _ args, _, _, _, _, h, hx => by
    simp only [Src.avoids] at hx
    simp only [check, checkArgs_avoids E args _ _ h hx]
  | .method _ e _ args, _, _, _, _, h, hx => by
    simp only [Src.avoids, Bool.and_eq_true] at hx
    simp only [check, check_avoids E e _ _ h hx.1, checkArgs_avoids E args _ _ h hx.2]
  | .matchE _ e arms, _, _, _, _, h, hx => by
    simp only [Src.avoids, Bool.and_eq_true] at hx
    simp only [check, check_avoids E e _ _ h hx.1, checkArms_avoids E arms _ _ _ _ h hx.2]

theorem checkArgs_avoids (E : Env) {x : Name} : ∀ (args : Args) {Γ' Γ : Scope} (k : Bool)
    (ts : List ETy), SameBut x Γ' Γ → args.avoids x = true →
      checkArgs E Γ' k ts args = checkArgs E Γ k ts args
  | .nil, _, _, _, _, _, _ => rfl
  | .cons e rest, _, _, _, _, h, hx => by
    simp only [Args.avoids, Bool.and_eq_true] at hx
    simp only [checkArgs, check_avoids E e _ _ h hx.1, checkArgs_avoids E rest _ _ h hx.2]

theorem checkArms_avoids (E : Env) {x : Name} : ∀ (arms : Arms) {Γ' Γ : Scope} (w : Option ETy)
    (k : Bool) (cs : Found (List (Name × List ETy))) (seen : List Name), SameBut x Γ' Γ →
      arms.avoids x = true → checkArms E Γ' w k cs seen arms = checkArms E Γ w k cs seen arms
  | .nil, _, _, _, _, _, _, _, _ => rfl
  | .cons _ _ _ body rest, _, _, _, _, _, _, h, hx => by
    simp only [Arms.avoids, Bool.and_eq_true] at hx
    simp only [checkArms, check_avoids E body _ _ (h.append _) hx.1,
      checkArms_avoids E rest _ _ _ _ h hx.2]

end

end Stilt.Recovery
