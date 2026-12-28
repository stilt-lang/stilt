import Stilt.Locks.Values

/-!
# What code without a site keeps of the world

A fact's promise is about the world: code that holds no site of `locks` holds no more cells than it
did, and code without a site of a capability has asked the outside nothing of it. `Site.Kept` is
such a relation between a world and a later one, kept by every step that is no site of the fact.

`Outcome.Clear K D L P x o`: every state `o` carries is one that `x` keeps to, every value and
frame in it is clear, a final value is one of which `P` holds, and a performance's rest, resumed
with a clear value in any world whose cells are clear, keeps to that world. What the code around a
performance runs before resuming it, the handler's body, is not the code's own.
-/

namespace Stilt

/-- What code without a site of a fact keeps of the world: a relation between a world and a later
one, which holds of a world and itself, passes through a third, and is kept by each step that is
no site: an operation that isn't one, letting cells go, and, when a `when` isn't one, holding
cells and putting values back. -/
structure Site.Kept (S : Site) where
  rel : World → World → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  run : ∀ {o : Op} {vs : List Value} {x : World} {v : Value} {y : World}, S.op o = false →
    o.run vs x = .ok (v, y) → rel x y
  letGo : ∀ before x : World, rel x (before.letGo x)
  take : S.held = false → ∀ {hs : List (Ty × Nat)} {x : World} {vs : List Value} {y : World},
    World.take hs x = .ok (vs, y) → rel x y
  put : S.held = false → ∀ (x : World) (h : Ty × Nat) (v : Value) (held : Bool),
    rel x (x.put h v held)

variable {S : Site} {K : S.Kept} {D : Decls} {L : List Name}

/-- Every state an outcome carries is clear and keeps to `x`, with clear values; a performance's
rest, resumed with a clear value in a world whose cells are clear, keeps to it. -/
def Outcome.Clear {S : Site} (K : S.Kept) {α : Type} (D : Decls) (L : List Name) (P : α → Prop)
    (x : World) : Outcome Copy.State α → Prop
  | .done a s => P a ∧ State.Clear S D L s ∧ K.rel x s.2
  | .raised e s => e.Clear S D L ∧ State.Clear S D L s ∧ K.rel x s.2
  | .jumped j s => j.Clear S D L ∧ State.Clear S D L s ∧ K.rel x s.2
  | .panicked _ s => State.Clear S D L s ∧ K.rel x s.2
  | .performed _ v s k => v.Clear S D L ∧ State.Clear S D L s ∧ K.rel x s.2 ∧
      ∀ u y, u.Clear S D L → World.Clear S D L y → Outcome.Clear K D L P y (k u y)
  | .outOfFuel | .stuck => True

/-- From a clear state, `m` ends keeping to its world, with clear values and states. -/
def Eval.Clear {S : Site} (K : S.Kept) {α : Type} (D : Decls) (L : List Name) (P : α → Prop)
    (m : Eval Copy.State α) : Prop :=
  ∀ s : Copy.State, State.Clear S D L s → (m s).Clear K D L P s.2

namespace Outcome.Clear

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {x : World}

/-- An earlier world is a base too. -/
theorem weaken {y : World} (hxy : K.rel x y) :
    ∀ {o : Outcome Copy.State α}, o.Clear K D L P y → o.Clear K D L P x
  | .done _ _, h | .raised _ _, h | .jumped _ _, h => ⟨h.1, h.2.1, K.trans hxy h.2.2⟩
  | .panicked _ _, h => ⟨h.1, K.trans hxy h.2⟩
  | .performed _ _ _ _, h => ⟨h.1, h.2.1, K.trans hxy h.2.2.1, h.2.2.2⟩
  | .outOfFuel, h | .stuck, h => h

theorem mono {R : α → Prop} (hPQ : ∀ a, P a → R a) :
    ∀ {x : World} {o : Outcome Copy.State α}, o.Clear K D L P x → o.Clear K D L R x
  | _, .done _ _, h => ⟨hPQ _ h.1, h.2⟩
  | _, .performed _ _ _ _, h =>
    ⟨h.1, h.2.1, h.2.2.1, fun u y hu hy => mono hPQ (h.2.2.2 u y hu hy)⟩
  | _, .raised _ _, h | _, .jumped _ _, h | _, .panicked _ _, h | _, .outOfFuel, h
  | _, .stuck, h => h

theorem fault {f : Fault} {s : Copy.State} (hs : State.Clear S D L s) (hx : K.rel x s.2) :
    (Outcome.fault f s : Outcome Copy.State α).Clear K D L P x := by
  cases f <;> first | exact ⟨hs, hx⟩ | trivial

/-- What follows each value an outcome reaches. -/
theorem bind {f : α → Copy.State → Outcome Copy.State β}
    (hf : ∀ a s, P a → State.Clear S D L s → (f a s).Clear K D L Q s.2) :
    ∀ {x : World} {o : Outcome Copy.State α}, o.Clear K D L P x → (o.bind f).Clear K D L Q x
  | _, .done a s, h => weaken h.2.2 (hf a s h.1 h.2.1)
  | _, .performed _ _ _ _, h =>
    ⟨h.1, h.2.1, h.2.2.1, fun u y hu hy => bind hf (h.2.2.2 u y hu hy)⟩
  | _, .raised _ _, h | _, .jumped _ _, h | _, .panicked _ _, h | _, .outOfFuel, h
  | _, .stuck, h => h

/-- A raise handed to a handler. -/
theorem handle {g : Value → Copy.State → Outcome Copy.State α}
    (hg : ∀ e s, e.Clear S D L → State.Clear S D L s → (g e s).Clear K D L P s.2) :
    ∀ {x : World} {o : Outcome Copy.State α}, o.Clear K D L P x → (o.handle g).Clear K D L P x
  | _, .raised e s, h => weaken h.2.2 (hg e s h.1 h.2.1)
  | _, .performed _ _ _ _, h =>
    ⟨h.1, h.2.1, h.2.2.1, fun u y hu hy => handle hg (h.2.2.2 u y hu hy)⟩
  | _, .done _ _, h | _, .jumped _ _, h | _, .panicked _ _, h | _, .outOfFuel, h
  | _, .stuck, h => h

theorem turn {R : Value → Prop} :
    ∀ {x : World} {o : Outcome Copy.State Value}, o.Clear K D L R x →
      o.turn.Clear K D L (fun _ => True) x
  | _, .done _ _, h => ⟨trivial, h.2⟩
  | _, .jumped .brk _, h => ⟨trivial, h.2⟩
  | _, .jumped .cont _, h => ⟨trivial, h.2⟩
  | _, .jumped (.ret _) _, h => h
  | _, .performed _ _ _ _, h =>
    ⟨h.1, h.2.1, h.2.2.1, fun u y hu hy => turn (h.2.2.2 u y hu hy)⟩
  | _, .raised _ _, h | _, .panicked _ _, h | _, .outOfFuel, h | _, .stuck, h => h

/-- A scope's end, which drops its binding from every frame. -/
theorem unbind (w : WriteBack) :
    ∀ {x : World} {o : Outcome Copy.State α}, o.Clear K D L P x →
      (o.unbind (Copy.memoryWith w)).Clear K D L P x
  | _, .done _ _, h | _, .raised _ _, h | _, .jumped _ _, h =>
    ⟨h.1, ⟨h.2.1.1.tail, h.2.1.2⟩, h.2.2⟩
  | _, .panicked _ _, h => ⟨⟨h.1.1.tail, h.1.2⟩, h.2⟩
  | _, .performed _ _ _ _, h =>
    ⟨h.1, ⟨h.2.1.1.tail, h.2.1.2⟩, h.2.2.1, fun u y hu hy => unbind w (h.2.2.2 u y hu hy)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

/-- A clause's outcome as the `with`'s, from a clear frame. -/
theorem lift (w : WriteBack) {s : Copy.State} (hs : Frame.Clear S D L s.1) :
    ∀ {x : World} {o : Outcome Copy.State α}, o.Clear K D L P x →
      (o.lift (Copy.memoryWith w) s).Clear K D L P x
  | _, .done _ _, h | _, .raised _ _, h | _, .jumped _ _, h => ⟨h.1, ⟨hs, h.2.1.2⟩, h.2.2⟩
  | _, .panicked _ _, h => ⟨⟨hs, h.1.2⟩, h.2⟩
  | _, .performed _ _ _ _, h =>
    ⟨h.1, ⟨hs, h.2.1.2⟩, h.2.2.1, fun u y hu hy => lift w hs (h.2.2.2 u y hu hy)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

/-- A `with`'s outcome, the cells its dropped rests hold let go. -/
theorem letGo (w : WriteBack) (before : World) :
    ∀ {x : World} {o : Outcome Copy.State α}, o.Clear K D L P x →
      (o.letGo (Copy.memoryWith w) before).Clear K D L P x
  | _, .done _ s, h | _, .raised _ s, h | _, .jumped _ s, h =>
    ⟨h.1, ⟨h.2.1.1, fun hc => (h.2.1.2 hc).letGo before⟩, K.trans h.2.2 (K.letGo before s.2)⟩
  | _, .panicked _ s, h =>
    ⟨⟨h.1.1, fun hc => (h.1.2 hc).letGo before⟩, K.trans h.2 (K.letGo before s.2)⟩
  | _, .performed _ _ _ _, h =>
    ⟨h.1, h.2.1, h.2.2.1, fun u y hu hy => letGo w before (h.2.2.2 u y hu hy)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

/-- Putting values back in their cells leaves a clear state, which the world before keeps to. -/
theorem putBack (w : WriteBack) (hheld : S.held = false) (held : Bool) :
    ∀ (cells : List (Name × Ty × Nat)) {s s' : Copy.State}, State.Clear S D L s →
      (Copy.memoryWith w).putBack held cells s = .ok s' →
      State.Clear S D L s' ∧ K.rel s.2 s'.2
  | [], s, _, hs, h => by cases h; exact ⟨hs, K.refl s.2⟩
  | (x, c) :: rest, (fr, y), s', hs, h => by
    simp only [Memory.putBack] at h
    cases hr : Copy.read fr x [] with
    | error e =>
      rw [show (Copy.memoryWith w).read (fr, y) x [] = .error e from hr] at h
      cases h
    | ok v =>
      rw [show (Copy.memoryWith w).read (fr, y) x [] = .ok v from hr] at h
      obtain ⟨h₁, h₂⟩ := putBack w hheld held rest (s := (fr, y.put c v held))
        ⟨hs.1, fun hc => (hs.2 hc).put c (hs.1.read hr) held⟩ h
      exact ⟨h₁, K.trans (K.put hheld y c v held) h₂⟩

theorem after (w : WriteBack) (hheld : S.held = false) {held : Bool}
    {cells : List (Name × Ty × Nat)} {s : Copy.State} {o : Copy.State → Outcome Copy.State α}
    (hs : State.Clear S D L s) (hx : K.rel x s.2)
    (ho : ∀ s', State.Clear S D L s' → K.rel x s'.2 → (o s').Clear K D L P x) :
    (Outcome.after ((Copy.memoryWith w).putBack held cells) s o).Clear K D L P x := by
  unfold Outcome.after
  cases hp : (Copy.memoryWith w).putBack held cells s with
  | ok s' =>
    obtain ⟨h₁, h₂⟩ := putBack (K := K) w hheld held cells hs hp
    exact ho s' h₁ (K.trans hx h₂)
  | error e => exact fault hs hx

/-- A `when`'s block, its names' values put back however it ends. -/
theorem release (w : WriteBack) (hheld : S.held = false) (cells : List (Name × Ty × Nat)) :
    ∀ {x : World} {o : Outcome Copy.State α}, o.Clear K D L P x →
      (o.release (Copy.memoryWith w) cells).Clear K D L P x
  | _, .done _ _, h | _, .raised _ _, h | _, .jumped _ _, h =>
    after w hheld h.2.1 h.2.2 fun _ h₁ h₂ => ⟨h.1, h₁, h₂⟩
  | _, .panicked _ _, h => after w hheld h.1 h.2 fun _ h₁ h₂ => ⟨h₁, h₂⟩
  | _, .performed _ _ _ _, h =>
    after w hheld h.2.1 h.2.2.1 fun _ h₁ h₂ =>
      ⟨h.1, h₁, h₂, fun u y hu hy => release w hheld cells (h.2.2.2 u y hu hy)⟩
  | _, .outOfFuel, h | _, .stuck, h => h

end Outcome.Clear

end Stilt
