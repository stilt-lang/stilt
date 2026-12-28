import Stilt.Counts.Memory

/-!
# Values without handles

A `Tree` is a number, or an object of trees. It is what an operation of strings reads and gives,
what a comparison reads, and what a program shows: the operations read their operands whole, at any
depth, and make new objects for what they give.
-/

namespace Stilt

namespace Counts

/-- A value that holds no handle, at any depth. -/
inductive Tree where
  | num (n : Int64)
  | node (ts : List Tree)
deriving Repr, Inhabited

instance (n : Nat) : OfNat Tree n := ⟨.num (.ofNat n)⟩

mutual

def Tree.decEq : (t u : Tree) → Decidable (t = u)
  | .num n, .num m => if h : n = m then .isTrue (by rw [h]) else .isFalse fun he => by
      injection he with he; exact h he
  | .node ts, .node us => match decEqs ts us with
    | .isTrue h => .isTrue (by rw [h])
    | .isFalse h => .isFalse fun he => by injection he with he; exact h he
  | .num _, .node _ => .isFalse nofun
  | .node _, .num _ => .isFalse nofun

def decEqs : (ts us : List Tree) → Decidable (ts = us)
  | [], [] => .isTrue rfl
  | t :: ts, u :: us => match t.decEq u, decEqs ts us with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse fun he => by injection he with he _; exact h he
    | _, .isFalse h => .isFalse fun he => by injection he with _ he; exact h he
  | [], _ :: _ => .isFalse nofun
  | _ :: _, [] => .isFalse nofun

end

instance : DecidableEq Tree := Tree.decEq

mutual

/-- A tree as a value. -/
def Tree.val : Tree → Val
  | .num n => .num n
  | .node ts => .node (treeVals ts)

def treeVals : List Tree → List Val
  | [] => []
  | t :: ts => t.val :: treeVals ts

end

/-- What `f` gives for each element of a list, in their order. -/
def each {α β : Type} (f : α → Except Stop β) : List α → Except Stop (List β)
  | [] => .ok []
  | a :: as => do return (← f a) :: (← each f as)

mutual

/-- A value as a tree, when it holds no handle. -/
def Val.whole : Val → Except Stop Tree
  | .num n => .ok (.num n)
  | .node vs => do return .node (← wholes vs)
  | .handle _ => .error .stuck

def wholes : List Val → Except Stop (List Tree)
  | [] => .ok []
  | v :: vs => do return (← v.whole) :: (← wholes vs)

end

mutual

/-- A tree read as a value is that tree. -/
theorem Tree.whole_val : ∀ t : Tree, t.val.whole = .ok t
  | .num _ => rfl
  | .node ts => by simp only [Tree.val, Val.whole, wholes_vals ts]; rfl

theorem wholes_vals : ∀ ts : List Tree, wholes (treeVals ts) = .ok ts
  | [] => rfl
  | t :: ts => by simp only [treeVals, wholes, t.whole_val, wholes_vals ts]; rfl

end

theorem treeVals_eq (ts : List Tree) : treeVals ts = ts.map Tree.val := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [treeVals, ih]; rfl

end Counts

end Stilt
