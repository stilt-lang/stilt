import Stilt.Check.ExprParts

/-!
# The rules of effects, of handlers and of forms

One function for each rule of `HasType` that `Stilt.Check.ExprRules` leaves: what an expression
raises, returns and performs, the handlers of effects, and the forms, which are typed as the
expressions that they mean.
-/

namespace Stilt.Check

variable {D : Decls} {scope : RowScope} (pairing : Pairing scope) (self : Infer D scope)
variable (Γ : Ctx) (fx : Effects) (want : Option Ty)

/-! ## Raising and returning -/

/-- `raise e`, of the error type of the row. -/
def raiseType (e : Expr) : Except Reason (Typed D scope Γ fx (.raise e)) :=
  match hE : fx.row.raise with
  | none => .error "raises where the row has no `raise`"
  | some E => do
    let ⟨h⟩ ← fitting self Γ fx e E
    return ⟨.never, let ⟨_, h, hf⟩ := h; .raise hE h hf⟩

/-- `try e`, of the type of `e`. -/
def tryType (e : Expr) : Except Reason (Typed D scope Γ fx (.try e)) := do
  let ⟨τ, h⟩ ← self Γ { fx with marked := true } want e
  return ⟨τ, .try h⟩

/-- `try e catch x => h`, whose operand and arm fit the type that it writes. -/
def tryCatchType (e : Expr) (E : Ty) (x : Name) (h : Expr) (τ : Ty) :
    Except Reason (Typed D scope Γ fx (.tryCatch e E x h τ)) := do
  let ⟨hE⟩ ← wellFormed? { scope with types := [] } E
  let ⟨hw⟩ ← wellFormed? scope τ
  let ⟨he⟩ ← fitting self Γ ⟨fx.row.withRaise E, true, true, fx.result, fx.breaks, fx.continues⟩ e τ
  let ⟨hh⟩ ← fitting self (Γ.bind x ⟨E, false⟩) fx h τ
  return ⟨τ, let ⟨_, he, hf⟩ := he; let ⟨_, hh, hf'⟩ := hh; .tryCatch hE hw he hf hh hf'⟩

/-- `return e`, whose value fits the result type of the body. -/
def returnType (e : Expr) : Except Reason (Typed D scope Γ fx (.return e)) := do
  let ⟨h⟩ ← fitting self Γ fx e fx.result
  return ⟨.never, let ⟨_, h, hf⟩ := h; .return h hf⟩

/-- `break`, in a loop that it may exit. -/
def breakType : Except Reason (Typed D scope Γ fx .break) :=
  if h : fx.breaks = true then .ok ⟨.never, .break h⟩ else .error "`break` outside a loop that it exits"

/-- `continue`, in a loop. -/
def continueType : Except Reason (Typed D scope Γ fx .continue) :=
  if h : fx.continues = true then .ok ⟨.never, .continue h⟩ else .error "`continue` outside a loop"

/-! ## Effects and handlers -/

/-- `resume(e)`, in the body of an operation that takes control. -/
def resumeType (e : Expr) : Except Reason (Typed D scope Γ fx (.perform .resume e)) :=
  match hr : fx.row.resume with
  | none => .error "`resume` outside an operation that takes control"
  | some (B, R) =>
    if hg : B.Ground ∧ R.Ground then do
      let ⟨h⟩ ← fitting self Γ fx e B
      return ⟨R, let ⟨_, h, hf⟩ := h; .resume hr hg.1 hg.2 h hf⟩
    else .error "`resume` at types that name parameters"

/-- `E.op(e)`, of an effect that the row holds, whose operation's row a call may have here. -/
def performType (op : Operation) (e : Expr) : Except Reason (Typed D scope Γ fx (.perform op e)) :=
  if hop : op = .resume then do
    let ⟨τ, h⟩ ← resumeType self Γ fx e
    return ⟨τ, hop ▸ h⟩
  else
    match hd : D.operation? op with
    | none => .error s!"`{op.effect}` declares no `{op.name}`"
    | some (A, B, r) =>
      if h : A.Ground ∧ B.Ground ∧ r.OfOperation then do
        let ⟨hr⟩ ← callAllowed? pairing fx (r.withEffect op.effect)
        let ⟨he⟩ ← fitting self Γ fx e A
        return ⟨B, let ⟨_, he, hf⟩ := he; .perform hop hd h.1 h.2.1 h.2.2 hr he hf⟩
      else .error s!"`{op.effect}.{op.name}` is declared at types that name parameters"

/-- The type that a handler which takes control gives: the result type of its operations' bodies, and
the type `σ` of the block when it has none. -/
def controlType (r : RecordDecl) (σ : Ty) : Ty :=
  match r.fields with
  | (_, .fn _ R _) :: _ => R
  | _ => σ

/-- `with h { block }`, of a handler that resumes every performance or that takes control. -/
def withType (E : Name) (control : Bool) (h b : Expr) :
    Except Reason (Typed D scope Γ fx (.withH E control h b)) :=
  match hE : D.effect? E with
  | none => .error s!"`{E}` is no effect"
  | some eff => do
    match ← self Γ fx none h with
    | ⟨.record R [], hh⟩ =>
      match hr : D.record? R with
      | none => throw s!"`{R}` is no record"
      | some r =>
        if hn : E ≠ Operation.resume.effect ∧ ∀ f ∈ r.fields, f.1 ∈ eff.ops.map Prod.fst then
          let ⟨σ, hb⟩ ← self Γ { fx with row := fx.row.withEffect E } want b
          if hc : control = false then
            let ⟨hf⟩ ← handlerFits? pairing fx eff r.fields none
            return ⟨σ, by rw [hc]; exact .withH hn.1 hE hh hr hf hb hn.2⟩
          else
            let τ := controlType r σ
            let ⟨hf⟩ ← handlerFits? pairing fx eff r.fields (some τ)
            let ⟨hσ⟩ ← fits? σ τ
            if hg : τ.Ground then
              return ⟨τ, by
                rw [Bool.not_eq_false _ |>.mp hc]
                exact .withControl hn.1 hE hh hr hf hb hσ hg hn.2⟩
            else throw s!"a handler that takes control at `{tyText τ}`, which names parameters"
        else throw s!"a handler of `{E}` that implements an operation it doesn't declare"
    | ⟨σ, _⟩ => throw s!"`{tyText σ}` is no handler"

/-- That each handle of a `when` is a binding. -/
def bindings? (hs : List Expr) : Checked (∀ h ∈ hs, ∃ x, h = .var x) :=
  Checked.all (fun
    | .var x => .ok ⟨x, rfl⟩
    | _ => .error "a `when` on what is no binding") hs

/-- `when a, b { block }`, on handles of distinct names. -/
def heldType (ns : List (Name × Ty)) (hs : List Expr) (body : Expr) :
    Except Reason (Typed D scope Γ fx (.held ns hs body)) := do
  let ⟨hw⟩ ← Checked.all (P := fun p : Name × Ty => p.2.WellFormed scope)
    (fun p => wellFormed? scope p.2) ns
  let ⟨hh⟩ ← exprsFit self Γ fx hs (ns.map fun p => .shared p.2)
  let ⟨hv⟩ ← bindings? hs
  let ⟨σ, hb⟩ ← self (Γ.holding ns) fx want body
  if hn : (ns.map Prod.fst).Nodup then return ⟨σ, .held hn hw hh hb hv⟩
  else throw "a `when` that holds one name twice"

/-! ## Forms -/

/-- A let-else, whose pattern is refutable and whose branch has type `Never`. -/
def letElseType (m : Expr) : Except Reason (Typed D scope Γ fx (.form .letElse m)) :=
  match m with
  | .match e τ [⟨p, bs, none, rest⟩, ⟨.wild, [], none, x⟩] => do
    let ⟨hp⟩ ← refutable? D p
    let ⟨σ, hx⟩ ← self Γ fx (some .never) x
    let ⟨τ', hm⟩ ← self Γ fx want (.match e τ [⟨p, bs, none, rest⟩, ⟨.wild, [], none, x⟩])
    if h : σ = .never ∧ τ' = τ then return ⟨τ, .letElse hp (h.1 ▸ hx) (h.2 ▸ hm)⟩
    else throw s!"the branch of a let-else has type `{tyText σ}`"
  | _ => .error "a let-else that isn't the `match` it means"

/-- `e₁ else e₂`, on an `Option`. -/
def orElseType (m : Expr) : Except Reason (Typed D scope Γ fx (.form .orElse m)) :=
  match m with
  | .match e₁ τ [⟨.variant T C [.bind v], [v'], none, .var v''⟩, ⟨.wild, [], none, e₂⟩] =>
    if h : C = "Some" ∧ v' = v ∧ v'' = v then do
      let ⟨hO⟩ ← isOption? D T
      let ⟨σ₁, h₁⟩ ← self Γ fx (some (.variant T [τ])) e₁
      let ⟨h₂⟩ ← fitting self Γ fx e₂ τ
      let ⟨τ', hm⟩ ← self Γ fx want
        (.match e₁ τ [⟨.variant T C [.bind v], [v'], none, .var v''⟩, ⟨.wild, [], none, e₂⟩])
      if ht : σ₁ = .variant T [τ] ∧ τ' = τ then
        return ⟨τ, by
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨rfl, rfl⟩ := ht
          obtain ⟨_, h₂, hf⟩ := h₂
          exact .orElse hO h₁ h₂ hf hm⟩
      else throw s!"`else` after `{tyText σ₁}`, which is no `Option` of `{tyText τ}`"
    else .error "a fallback that isn't the `match` it means"
  | _ => .error "a fallback that isn't the `match` it means"

/-- The forms whose meaning `Form.Shaped` shapes. -/
def ofShape : Form → Bool
  | .compound | .intFloat | .optionField | .update | .element | .viewIndex => true
  | _ => false

/-- A form, typed as the expression that it means, which has the shape of the form. -/
def formType (k : Form) (m : Expr) : Except Reason (Typed D scope Γ fx (.form k m)) :=
  match k with
  | .letElse => letElseType self Γ fx want m
  | .orElse => orElseType self Γ fx want m
  | k => do
    let ⟨τ, h⟩ ← self Γ fx want m
    if hk : k.meant = true then return ⟨τ, .form hk h⟩
    else if ofShape k then
      let ⟨hs⟩ ← shaped? k m
      return ⟨τ, .shaped hs h⟩
    else
      let ⟨ht⟩ ← taskForm? D k m τ
      return ⟨τ, .task ht h⟩

end Stilt.Check
