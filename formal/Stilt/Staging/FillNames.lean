import Stilt.Staging.FillFree

/-!
# The names that filled code uses and binds

`fill_free` says which variable of an expansion is whose, when the template binds only its own
names. A quote may also bind a name of the user's, one that a macro read from a token and splices
as a binding (macros.tokens-and-code). It then binds the user's variables on purpose, and hygiene is
no longer about it. What holds of every template is where its names come from: `fill_uses` and
`fill_binds` say that filling writes no name that neither the template nor a fragment has.
-/

namespace Stilt.Staging

mutual

/-- The names that an expression binds, at any depth. -/
def binds : Expr → List Name
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method .. => []
  | .record _ _ fs => fieldsBinds fs
  | .variant _ _ _ es | .list _ es | .op _ es | .view es => allBinds es
  | .field e _ | .raise e | .try e | .form _ e | .return e | .loop e | .perform _ e => binds e
  | .index a b | .seq a b | .while a b | .withH _ _ a b => binds a ++ binds b
  | .closure ps _ _ b => ps.map (·.name) ++ binds b
  | .call f args _ => binds f ++ argsBinds args
  | .letIn y _ a b | .varIn y _ a b | .for y _ a b | .tryCatch a _ y b _ => y :: (binds a ++ binds b)
  | .assign ⟨_, path⟩ e => pathBinds path ++ binds e
  | .if c _ a b => binds c ++ (binds a ++ binds b)
  | .match e _ arms => binds e ++ armsBinds arms
  | .held ns hs b => ns.map (·.1) ++ (allBinds hs ++ binds b)

def allBinds : List Expr → List Name
  | [] => []
  | e :: es => binds e ++ allBinds es

def fieldsBinds : List (Name × Expr) → List Name
  | [] => []
  | (_, e) :: fs => binds e ++ fieldsBinds fs

def argsBinds : List Arg → List Name
  | [] => []
  | .value e :: args => binds e ++ argsBinds args
  | .inout ⟨_, path⟩ :: args => pathBinds path ++ argsBinds args

def pathBinds : List Projection → List Name
  | [] => []
  | .field _ :: path => pathBinds path
  | .index i :: path => binds i ++ pathBinds path

def armsBinds : List Stilt.Arm → List Name
  | [] => []
  | ⟨_, bs, g, b⟩ :: arms => bs ++ (guardBinds g ++ (binds b ++ armsBinds arms))

def guardBinds : Option Expr → List Name
  | none => []
  | some g => binds g

end

variable {ρ : Fragments} {x : Name}

/-- `x` is of the template, or of a fragment. -/
def FromFill (ρ : Fragments) (P : Prop) (Q : Expr → Prop) : Prop := P ∨ ∃ z e, ρ.lookup z = some e ∧ Q e

theorem FromFill.imp {P P' : Prop} {Q : Expr → Prop} (h : FromFill ρ P Q) (hP : P → P') : FromFill ρ P' Q :=
  h.elim (fun h => .inl (hP h)) .inr

mutual

/-- **Filling uses no name but the template's and the fragments'**, whatever the template binds. -/
theorem fill_uses : ∀ (t : Expr), (fill ρ t).free x = true →
    FromFill ρ (t.free x = true) (·.free x = true)
  | .var y, h => by
    simp only [fill] at h
    cases hy : ρ.lookup y with
    | none => rw [hy] at h; exact .inl h
    | some e => rw [hy] at h; exact .inr ⟨y, e, hy, h⟩
  | .move _, h | .form _ _, h | .held .., h => .inl h
  | .int _, h | .bool _, h | .unit, h | .break, h | .continue, h | .fnRef .., h | .method .., h => .inl h
  | .record _ _ fs, h => fieldsFill_uses fs h
  | .variant _ _ _ es, h | .list _ es, h | .op _ es, h | .view es, h => allFill_uses es h
  | .field e _, h | .raise e, h | .try e, h | .return e, h | .loop e, h | .perform _ e, h => fill_uses e h
  | .index a b, h | .seq a b, h | .while a b, h | .withH _ _ a b, h => by
    simp only [fill, Expr.free, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h => (fill_uses a h).imp .inl) fun h => (fill_uses b h).imp .inr
  | .closure ps _ _ b, h => by
    simp only [fill, Expr.free, Bool.and_eq_true] at h ⊢
    exact (fill_uses b h.2).imp fun h' => ⟨h.1, h'⟩
  | .call f args _, h => by
    simp only [fill, Expr.free, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h => (fill_uses f h).imp .inl) fun h => (argsFill_uses args h).imp .inr
  | .letIn y _ a b, h | .varIn y _ a b, h | .for y _ a b, h | .tryCatch a _ y b _, h => by
    simp only [fill, Expr.free, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.elim (fun h => (fill_uses a h).imp .inl) fun h => (fill_uses b h.2).imp fun h' => .inr ⟨h.1, h'⟩
  | .assign ⟨y, path⟩ e, h => by
    simp only [fill, Expr.free, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl (.inl h))
    · exact (pathFill_uses path h).imp fun h => .inl (.inr h)
    · exact (fill_uses e h).imp .inr
  | .if c _ a b, h => by
    simp only [fill, Expr.free, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · exact (fill_uses c h).imp fun h => .inl (.inl h)
    · exact (fill_uses a h).imp fun h => .inl (.inr h)
    · exact (fill_uses b h).imp .inr
  | .match e _ arms, h => by
    simp only [fill, Expr.free, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h => (fill_uses e h).imp .inl) fun h => (armsFill_uses arms h).imp .inr

theorem allFill_uses : ∀ (es : List Expr), exprsFree x (fillAll ρ es) = true →
    FromFill ρ (exprsFree x es = true) (·.free x = true)
  | [], h => .inl h
  | e :: es, h => by
    simp only [fillAll, exprsFree, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h => (fill_uses e h).imp .inl) fun h => (allFill_uses es h).imp .inr

theorem fieldsFill_uses : ∀ (fs : List (Name × Expr)), fieldsFree x (fillFields ρ fs) = true →
    FromFill ρ (fieldsFree x fs = true) (·.free x = true)
  | [], h => .inl h
  | (_, e) :: fs, h => by
    simp only [fillFields, fieldsFree, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h => (fill_uses e h).imp .inl) fun h => (fieldsFill_uses fs h).imp .inr

theorem argsFill_uses : ∀ (args : List Arg), argsFree x (fillArgs ρ args) = true →
    FromFill ρ (argsFree x args = true) (·.free x = true)
  | [], h => .inl h
  | .value e :: args, h => by
    simp only [fillArgs, argsFree, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h => (fill_uses e h).imp .inl) fun h => (argsFill_uses args h).imp .inr
  | .inout ⟨y, path⟩ :: args, h => by
    simp only [fillArgs, argsFree, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl (.inl h))
    · exact (pathFill_uses path h).imp fun h => .inl (.inr h)
    · exact (argsFill_uses args h).imp .inr

theorem pathFill_uses : ∀ (path : List Projection), pathFree x (fillPath ρ path) = true →
    FromFill ρ (pathFree x path = true) (·.free x = true)
  | [], h => .inl h
  | .field _ :: path, h => pathFill_uses path h
  | .index i :: path, h => by
    simp only [fillPath, pathFree, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h => (fill_uses i h).imp .inl) fun h => (pathFill_uses path h).imp .inr

theorem armsFill_uses : ∀ (arms : List Stilt.Arm), armsFree x (fillArms ρ arms) = true →
    FromFill ρ (armsFree x arms = true) (·.free x = true)
  | [], h => .inl h
  | ⟨_, bs, g, b⟩ :: arms, h => by
    simp only [fillArms, armsFree, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with ⟨hb, h | h⟩ | h
    · exact (guardFill_uses g h).imp fun h => .inl ⟨hb, .inl h⟩
    · exact (fill_uses b h).imp fun h => .inl ⟨hb, .inr h⟩
    · exact (armsFill_uses arms h).imp .inr

theorem guardFill_uses : ∀ (g : Option Expr), guardFree x (fillGuard ρ g) = true →
    FromFill ρ (guardFree x g = true) (·.free x = true)
  | none, h => .inl h
  | some g, h => fill_uses g h

end

mutual

/-- **Filling binds no name but the template's and the fragments'.** -/
theorem fill_binds : ∀ (t : Expr), x ∈ binds (fill ρ t) → FromFill ρ (x ∈ binds t) (x ∈ binds ·)
  | .var y, h => by
    simp only [fill] at h
    cases hy : ρ.lookup y with
    | none => rw [hy] at h; exact .inl h
    | some e => rw [hy] at h; exact .inr ⟨y, e, hy, h⟩
  | .move _, h | .form _ _, h | .held .., h => .inl h
  | .int _, h | .bool _, h | .unit, h | .break, h | .continue, h | .fnRef .., h | .method .., h => .inl h
  | .record _ _ fs, h => fieldsFill_binds fs h
  | .variant _ _ _ es, h | .list _ es, h | .op _ es, h | .view es, h => allFill_binds es h
  | .field e _, h | .raise e, h | .try e, h | .return e, h | .loop e, h | .perform _ e, h => fill_binds e h
  | .index a b, h | .seq a b, h | .while a b, h | .withH _ _ a b, h => by
    simp only [fill, binds, List.mem_append] at h ⊢
    exact h.elim (fun h => (fill_binds a h).imp .inl) fun h => (fill_binds b h).imp .inr
  | .closure ps _ _ b, h => by
    simp only [fill, binds, List.mem_append] at h ⊢
    exact h.elim (fun h => .inl (.inl h)) fun h => (fill_binds b h).imp .inr
  | .call f args _, h => by
    simp only [fill, binds, List.mem_append] at h ⊢
    exact h.elim (fun h => (fill_binds f h).imp .inl) fun h => (argsFill_binds args h).imp .inr
  | .letIn y _ a b, h | .varIn y _ a b, h | .for y _ a b, h | .tryCatch a _ y b _, h => by
    simp only [fill, binds, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact (fill_binds a h).imp fun h => .inr (.inl h)
    · exact (fill_binds b h).imp fun h => .inr (.inr h)
  | .assign ⟨y, path⟩ e, h => by
    simp only [fill, binds, List.mem_append] at h ⊢
    exact h.elim (fun h => (pathFill_binds path h).imp .inl) fun h => (fill_binds e h).imp .inr
  | .if c _ a b, h => by
    simp only [fill, binds, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact (fill_binds c h).imp .inl
    · exact (fill_binds a h).imp fun h => .inr (.inl h)
    · exact (fill_binds b h).imp fun h => .inr (.inr h)
  | .match e _ arms, h => by
    simp only [fill, binds, List.mem_append] at h ⊢
    exact h.elim (fun h => (fill_binds e h).imp .inl) fun h => (armsFill_binds arms h).imp .inr

theorem allFill_binds : ∀ (es : List Expr), x ∈ allBinds (fillAll ρ es) →
    FromFill ρ (x ∈ allBinds es) (x ∈ binds ·)
  | [], h => .inl h
  | e :: es, h => by
    simp only [fillAll, allBinds, List.mem_append] at h ⊢
    exact h.elim (fun h => (fill_binds e h).imp .inl) fun h => (allFill_binds es h).imp .inr

theorem fieldsFill_binds : ∀ (fs : List (Name × Expr)), x ∈ fieldsBinds (fillFields ρ fs) →
    FromFill ρ (x ∈ fieldsBinds fs) (x ∈ binds ·)
  | [], h => .inl h
  | (_, e) :: fs, h => by
    simp only [fillFields, fieldsBinds, List.mem_append] at h ⊢
    exact h.elim (fun h => (fill_binds e h).imp .inl) fun h => (fieldsFill_binds fs h).imp .inr

theorem argsFill_binds : ∀ (args : List Arg), x ∈ argsBinds (fillArgs ρ args) →
    FromFill ρ (x ∈ argsBinds args) (x ∈ binds ·)
  | [], h => .inl h
  | .value e :: args, h => by
    simp only [fillArgs, argsBinds, List.mem_append] at h ⊢
    exact h.elim (fun h => (fill_binds e h).imp .inl) fun h => (argsFill_binds args h).imp .inr
  | .inout ⟨y, path⟩ :: args, h => by
    simp only [fillArgs, argsBinds, List.mem_append] at h ⊢
    exact h.elim (fun h => (pathFill_binds path h).imp .inl) fun h => (argsFill_binds args h).imp .inr

theorem pathFill_binds : ∀ (path : List Projection), x ∈ pathBinds (fillPath ρ path) →
    FromFill ρ (x ∈ pathBinds path) (x ∈ binds ·)
  | [], h => .inl h
  | .field _ :: path, h => pathFill_binds path h
  | .index i :: path, h => by
    simp only [fillPath, pathBinds, List.mem_append] at h ⊢
    exact h.elim (fun h => (fill_binds i h).imp .inl) fun h => (pathFill_binds path h).imp .inr

theorem armsFill_binds : ∀ (arms : List Stilt.Arm), x ∈ armsBinds (fillArms ρ arms) →
    FromFill ρ (x ∈ armsBinds arms) (x ∈ binds ·)
  | [], h => .inl h
  | ⟨_, bs, g, b⟩ :: arms, h => by
    simp only [fillArms, armsBinds, List.mem_append] at h ⊢
    rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact (guardFill_binds g h).imp fun h => .inr (.inl h)
    · exact (fill_binds b h).imp fun h => .inr (.inr (.inl h))
    · exact (armsFill_binds arms h).imp fun h => .inr (.inr (.inr h))

theorem guardFill_binds : ∀ (g : Option Expr), x ∈ guardBinds (fillGuard ρ g) →
    FromFill ρ (x ∈ guardBinds g) (x ∈ binds ·)
  | none, h => .inl h
  | some g, h => fill_binds g h

end

end Stilt.Staging
