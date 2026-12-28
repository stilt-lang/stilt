import Stilt.Generics.Commute
import Stilt.Handling
import Stilt.Whens

/-!
# Facts of a function's own source, and the fact `locks`

`locks` and the eight capabilities (`Stilt.Capabilities`) are facts that a function has through
its own source (facts.inference and facts.calls-through-function-values): a function has the fact
when its body holds a site of it, or names a function that has it, called or used as a value, and
a closure literal's body is part of the code that writes it, a handler's bodies among them. A call
through a function value adds nothing: `Expr.clear` reads the callee as any expression, and a
function value is no site. A `with` and a performance add nothing either. A `Site` says which
operations, forms and `when`s are sites of the fact.

`Decls.having` is the set of functions that have the fact: the least fixed point of
`Decls.sites`, from no function, each round adding the functions whose bodies hold a
site given the last. The sets grow, so they settle within one round for each function;
the model counts that many rounds and one more, and takes every function as having the fact if
they haven't settled, which is no less than the fixed point. Either way the set is closed:
a function outside it has a body without a site (`Decls.having_closed`).

shared.locks: running a `when` gives a function the fact `locks` (`Site.locks`, `Decls.locks`).
E0430 rejects a `when` whose block holds a site of `locks`: `Program.Locks` asks it of the
block of every `when` the program writes, those in closure literals included
(`Program.whenBlocks`). The model leaves out `without locks` (E0204 at each site) and what
`stilt show` prints.
-/

namespace Stilt

/-- The sites of a fact that code has through its own source: the operations and the forms that
are, and whether a `when` is. Instantiation changes none of them. -/
structure Site where
  op : Op → Bool
  form : Form → Bool
  held : Bool
  op_substTys : ∀ (s : TySubst) (o : Op), op (o.substTys s) = op o

/-- Whether a method `Trait.m` may be a function of `L`: the function `m` of some impl of the
trait is. A use whose type has no head yet, inside a generic body, counts each impl it may
pick. -/
def Decls.methodIn (D : Decls) (L : List Name) (trait m : Name) : Bool :=
  D.traitImpls.any fun i => i.trait == trait && decide (implName trait i.type m ∈ L)

mutual

/-- Whether `e` holds no site of the fact, the functions of `L` being those that have it
(facts.inference): no operation, form or `when` that is one, no use of a function of `L`, called or
as a value, and no closure literal whose body holds one. A call through a function value adds
nothing (facts.calls-through-function-values), nor does a performance or a `with`. -/
def Expr.clear (S : Site) (D : Decls) (L : List Name) : Expr → Bool
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue => true
  | .fnRef f _ _ => decide (f ∉ L)
  | .method t m _ => !D.methodIn L t m
  | .held _ hs b => !S.held && (exprsClear S D L hs && b.clear S D L)
  | .closure _ _ _ body => body.clear S D L
  | .record _ _ fields => fieldsClear S D L fields
  | .op o es => !S.op o && exprsClear S D L es
  | .form k e => !S.form k && e.clear S D L
  | .variant _ _ _ es | .list _ es | .view es => exprsClear S D L es
  | .field e _ | .raise e | .try e | .return e | .loop e | .perform _ e => e.clear S D L
  | .index a b | .seq a b | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b | .while a b
  | .tryCatch a _ _ b _ | .withH _ _ a b => a.clear S D L && b.clear S D L
  | .call callee args _ => callee.clear S D L && argsClear S D L args
  | .assign ⟨_, path⟩ value => pathClear S D L path && value.clear S D L
  | .if c _ a b => c.clear S D L && a.clear S D L && b.clear S D L
  | .match e _ arms => e.clear S D L && armsClear S D L arms

def exprsClear (S : Site) (D : Decls) (L : List Name) : List Expr → Bool
  | [] => true
  | e :: es => e.clear S D L && exprsClear S D L es

def fieldsClear (S : Site) (D : Decls) (L : List Name) : List (Name × Expr) → Bool
  | [] => true
  | (_, e) :: fields => e.clear S D L && fieldsClear S D L fields

def argsClear (S : Site) (D : Decls) (L : List Name) : List Arg → Bool
  | [] => true
  | .value e :: args => e.clear S D L && argsClear S D L args
  | .inout ⟨_, path⟩ :: args => pathClear S D L path && argsClear S D L args

def pathClear (S : Site) (D : Decls) (L : List Name) : List Projection → Bool
  | [] => true
  | .field _ :: path => pathClear S D L path
  | .index i :: path => i.clear S D L && pathClear S D L path

def armsClear (S : Site) (D : Decls) (L : List Name) : List Arm → Bool
  | [] => true
  | ⟨_, _, guard, body⟩ :: arms => guardClear S D L guard && body.clear S D L && armsClear S D L arms

def guardClear (S : Site) (D : Decls) (L : List Name) : Option Expr → Bool
  | none => true
  | some g => g.clear S D L

end

/-- The functions whose bodies hold a site of the fact, given that those of `L` have it. -/
def Decls.sites (S : Site) (D : Decls) (L : List Name) : List Name :=
  (D.fns.filter fun d => !d.body.clear S D L).map (·.name)

/-- `k` more rounds of `sites` from `L`, stopping once a round adds nothing; every
function once no round is left. -/
def Decls.havingAfter (S : Site) (D : Decls) : Nat → List Name → List Name
  | 0, _ => D.fns.map (·.name)
  | k + 1, L =>
    let L' := D.sites S L
    if L'.all (· ∈ L) then L else D.havingAfter S k L'

/-- The functions that have the fact (facts.inference): the fixed point of `sites` from no
function. -/
def Decls.having (S : Site) (D : Decls) : List Name := D.havingAfter S (D.fns.length + 1) []

/-- Every function outside `L` has a body without a site of the fact. -/
def Decls.SitesClosed (S : Site) (D : Decls) (L : List Name) : Prop :=
  ∀ d ∈ D.fns, d.name ∉ L → d.body.clear S D L = true

theorem Decls.havingAfter_closed (S : Site) (D : Decls) : ∀ (k : Nat) (L : List Name),
    D.SitesClosed S (D.havingAfter S k L)
  | 0, _, d, hd, hn => absurd (List.mem_map_of_mem hd) hn
  | k + 1, L, d, hd, hn => by
    simp only [Decls.havingAfter] at hn ⊢
    split <;> rename_i hall
    · rw [ite_eq_left hall] at hn
      cases hb : d.body.clear S D L with
      | true => rfl
      | false =>
        refine absurd (List.all_eq_true.1 hall d.name ?_) (by simpa using hn)
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨hd, by simp [hb]⟩)
    · rw [ite_eq_right hall] at hn
      exact Decls.havingAfter_closed S D k _ d hd hn

/-- The functions outside `Decls.having` have bodies without a site of the fact. -/
theorem Decls.having_closed (S : Site) (D : Decls) : D.SitesClosed S (D.having S) :=
  D.havingAfter_closed S _ _

/-! ## `locks` -/

/-- The one site of `locks` that isn't a function's use is a `when` (shared.locks). -/
def Site.locks : Site := ⟨fun _ => false, fun _ => false, true, fun _ _ => rfl⟩

/-- Whether `e` holds no site of `locks`, the functions of `L` being those that have it
(shared.locks): no `when`, no use of a function of `L`, called or as a value, and no closure
literal whose body holds one. Of that paragraph, this states what it says of `locks`: the implicit
effects and capabilities are other checks'. -/
abbrev Expr.lockFree (e : Expr) (D : Decls) (L : List Name) : Bool := e.clear .locks D L

/-- The functions that have the inferred fact `locks` (shared.locks and facts.inference). -/
abbrev Decls.locks (D : Decls) : List Name := D.having .locks

/-- The blocks of the `when`s of every body of a program, and of `main`, those in closure
literals included. -/
def Program.whenBlocks (p : Program) : List Expr := p.whens.map Prod.snd

/-- E0430 (shared.locks): no `when` of the program has a block that holds a site of `locks`,
which would be a `when` inside a `when`. -/
def Program.Locks (p : Program) : Prop :=
  ∀ b ∈ p.whenBlocks, b.lockFree p.decls p.decls.locks = true

end Stilt
