import Stilt.Check.ExprEq
import Stilt.Check.ExprTypes

/-!
# The shapes of forms

That the meaning of a form has the shape that `HasType.shaped` asks (`Form.Shaped`): a compound
assignment, an integer literal at a float type, a field read through an `Option`, a record update,
an assignment through a map's element and an index of a view. Each check reads the parts of the
shape off the expression, builds the shape from them, and compares the two (`sameExpr`).
-/

namespace Stilt.Check

/-! ## Bindings of temporaries -/

/-- An expression's leading `let`s, and what they are around. -/
def unlet : (m : Expr) → { p : List (Name × Ty × Expr) × Expr // m = Expr.lets p.1 p.2 }
  | .letIn x τ i body => let ⟨(ts, e), h⟩ := unlet body; ⟨((x, τ, i) :: ts, e), by rw [h]; rfl⟩
  | m => ⟨([], m), rfl⟩

/-- The parts of `lets ts (let v: σ = e in rest)`. -/
structure Lets where
  before : List (Name × Ty × Expr)
  name : Name
  type : Ty
  init : Expr
  rest : Expr

/-- The expression of the parts. -/
def Lets.expr (l : Lets) : Expr := Expr.lets l.before (.letIn l.name l.type l.init l.rest)

/-- An expression's leading `let`s, the last apart, and what they are around. -/
def unletLast : (m : Expr) → Option { l : Lets // m = l.expr }
  | .letIn x τ i body => match unletLast body with
    | some ⟨l, h⟩ => some ⟨{ l with before := (x, τ, i) :: l.before }, by rw [h]; rfl⟩
    | none => some ⟨⟨[], x, τ, i, body⟩, rfl⟩
  | _ => none

/-- That a projection's index, if it has one, is one of the temporaries `ts`. -/
def indexedBy? (ts : List Name) : (q : Projection) → Checked (q.IndexedBy ts)
  | .field f => .ok ⟨.inl ⟨f, rfl⟩⟩
  | .index (.var t) =>
    if h : t ∈ ts then .ok ⟨.inr ⟨t, h, rfl⟩⟩ else .error s!"the index `{t}` is no temporary of the form"
  | .index _ => .error "an index of the form is no variable"

/-- That two parts of a form are the same. -/
def matching {α : Type} {a b : α} (s : Same a b) (what : String) : Checked (a = b) :=
  match s with
  | some h => .ok h
  | none => .error s!"the form's {what} isn't the one it means"

/-! ## Compound assignments -/

/-- That an operation is the `op` of a compound assignment `op=` (syntax.blocks). -/
def assignOp? (o : Op) : Checked (o.isAssignOp = true) :=
  if h : o.isAssignOp = true then .ok ⟨h⟩ else .error "an operation that no compound assignment has"

/-- That an expression is a compound assignment (values.compound-assignment-order). -/
def compound? (m : Expr) : Checked m.Compound :=
  match unletLast m with
  | none => .error "a compound assignment without its temporary"
  | some ⟨⟨ts, v, σ, e, rest⟩, hm⟩ =>
    match rest with
    | .assign P (.op o [r, .var v']) => do
      let ⟨hP⟩ ← Checked.all (indexedBy? (ts.map (·.1))) P.path
      let ⟨hr⟩ ← matching (sameExpr r P.read) "place"
      let ⟨hv⟩ ← matching (same v' v) "operand"
      let ⟨ho⟩ ← assignOp? o
      return ⟨by rw [hm, hr, hv]; exact .path hP ho⟩
    | .assign P (.op (.map .insert) [r, .var k, .op o [.op (.map .index) [r', .var k'], .var v']]) => do
      let ⟨hP⟩ ← Checked.all (indexedBy? (ts.map (·.1))) P.path
      let ⟨hr⟩ ← matching (sameExpr r P.read) "place"
      let ⟨hr'⟩ ← matching (sameExpr r' P.read) "place"
      let ⟨hv⟩ ← matching (same (v', k') (v, k)) "operand"
      let ⟨ho⟩ ← assignOp? o
      if hk : k ∈ ts.map (·.1) then
        return ⟨by cases hv; rw [hm, hr, hr']; exact .entry hP hk ho⟩
      else throw "the key of a compound assignment is no temporary"
    | _ => .error "no compound assignment"

/-! ## Integer literals at a float type -/

/-- That a float type represents an integer exactly (numbers.integer-literals). -/
def represents? (k : FloatTy) (n : Nat) : Checked (k.Represents n) :=
  -- The least exponent that leaves the significand within the precision.
  let e (precision : Nat) := n.log2 + 1 - precision
  let why := s!"`{n}` has no exact `{k.name}`"
  match k with
  | .f32 =>
    if h : n = n / 2 ^ e 24 * 2 ^ e 24 ∧ n / 2 ^ e 24 < 2 ^ 24 ∧ e 24 + 24 ≤ 128 then .ok ⟨_, _, h⟩
    else .error why
  | .f64 =>
    if h : n = n / 2 ^ e 53 * 2 ^ e 53 ∧ n / 2 ^ e 53 < 2 ^ 53 ∧ e 53 + 53 ≤ 1024 then .ok ⟨_, _, h⟩
    else .error why

/-! ## Fields through an `Option` -/

/-- That an expression reads a field through an `Option` (types.fields-through-option): the
field's name and the scrutinee. -/
def throughOption? : (m : Expr) → Except Reason { p : Name × Expr // Expr.ThroughOption p.1 p.2 m }
  | .match e τ [⟨.variant O "Some" [.bind x], [x'], none, r⟩,
      ⟨.variant O' "None" [], [], none, .variant O'' [U] "None" []⟩] =>
    if h : τ = U.option ∧ O = optionName ∧ O' = optionName ∧ O'' = optionName ∧ x' = x then
      match r with
      | .field (.var y) f =>
        if hy : y = x then .ok ⟨(f, e), by
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; subst hy; exact .field⟩
        else .error "a field read through an `Option` of another value"
      | .variant Q [V] "Some" [.field (.var y) f] =>
        if hy : y = x ∧ Q = optionName ∧ V = U then .ok ⟨(f, e), by
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; obtain ⟨rfl, rfl, rfl⟩ := hy; exact .some⟩
        else .error "a field read through an `Option` of another value"
      | .form .optionField m =>
        match throughOption? m with
        | .ok ⟨(f, .var y), hm⟩ =>
          if hy : y = x then .ok ⟨(f, e), by
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; subst hy; exact .through hm⟩
          else .error "a field read through an `Option` of another value"
        | .ok _ => .error "a field read through an `Option` of another value"
        | .error why => .error why
      | _ => .error "no field read through an `Option`"
    else .error "no field read through an `Option`"
  | _ => .error "no field read through an `Option`"

/-! ## Record updates -/

/-- Whether an expression is the variable `x`. -/
def isVar (x : Name) : Expr → Bool
  | .var y => y == x
  | _ => false

theorem eq_of_isVar {x : Name} {e : Expr} (h : isVar x e = true) : e = .var x := by
  cases e <;> simp_all [isVar]

/-- That a field of an update's record is one written or one copied from the base. -/
def updateField? (ws ts : List Name) (b : Name) : (fe : Name × Expr) → Checked (Expr.UpdateField ws ts b fe)
  | (f, .var t) =>
    if h : (f, t) ∈ ws.zip ts then .ok ⟨.inl ⟨t, h, rfl⟩⟩ else .error s!"the update writes no field `{f}`"
  | (f, .field (.var b') g) =>
    if h : f ∉ ws ∧ b' = b ∧ g = f then .ok ⟨.inr ⟨h.1, by rw [h.2.1, h.2.2]⟩⟩
    else .error s!"the update copies the field `{f}` from elsewhere"
  | (f, _) => .error s!"the update's field `{f}` is neither written nor copied"

/-- That an expression is a record update (records.update-fields). -/
def update? : (m : Expr) → Checked m.Update
  | .letIn b (.record R args) base body =>
    match unlet body with
    | ⟨(ts, .record R' args' fields), hb⟩ => do
      let names := ts.map (·.1)
      -- The field that each temporary holds: the one that the record reads from it.
      let ws := names.map fun t => ((fields.find? fun fe => isVar t fe.2).map (·.1)).getD ""
      if h : R' = R ∧ args' = args ∧ ws.Nodup ∧ ws.length = ts.length then
        let ⟨hw⟩ ← Checked.all (P := fun p : Name × Name => (p.1, Expr.var p.2) ∈ fields) (fun p =>
          match hf : fields.find? fun fe => fe.1 == p.1 && isVar p.2 fe.2 with
          | some fe => .ok ⟨by
              have h := List.find?_some hf
              rw [Bool.and_eq_true, beq_iff_eq] at h
              rw [← h.1, ← eq_of_isVar h.2]
              exact List.mem_of_find?_eq_some hf⟩
          | none => .error s!"the update's record lacks the field `{p.1}` that it writes") (ws.zip names)
        let ⟨hf⟩ ← Checked.all (updateField? ws names b) fields
        return ⟨by rw [hb, h.1, h.2.1]; exact .mk h.2.2.1 h.2.2.2 hw hf⟩
      else throw "the update builds another record than its base's, or writes a field twice"
    | _ => .error "a record update that builds no record"
  | _ => .error "a record update without its base"

/-! ## Assignments through a map's element -/

/-- What an assignment through a map's element stores: how it stores a value, the read of the part
that it writes, and what it writes there. -/
structure Through (ts : List Name) (m : Expr) where
  store : Expr → Expr
  read : Expr
  written : Expr
  entry : Expr.ThroughEntry ts store read
  eq : m = store written

/-- Follows the copies of the parts that an assignment through a map's element writes, from the
part `r`, stored by `T`, in to what is written. -/
def through? (ts : List Name) : (x : Expr) → (T : Expr → Expr) → (r : Expr) →
    Expr.ThroughEntry ts T r → Except Reason (Through ts (T x))
  | .varIn n τ r' (.seq (.assign ⟨n', [q]⟩ w) (.var n'')), T, r, hT => do
    let ⟨hr⟩ ← matching (sameExpr r' r) "part"
    let ⟨hn⟩ ← matching (same (n', n'') (n, n)) "copy"
    let ⟨hq⟩ ← indexedBy? ts q
    let t ← through? ts w _ _ (.step (n := n) (τ := τ) hT hq)
    return { t with eq := by cases hn; rw [hr]; exact t.eq }
  | x, T, r, hT => .ok ⟨T, r, x, hT, rfl⟩

/-- That an expression is an assignment through a map's element (std.map-element-places). -/
def element? (m : Expr) : Checked m.ThroughElement :=
  match unletLast m with
  | none => .error "an assignment through a map's element without its temporaries"
  | some ⟨⟨ts, v, σ, e, rest⟩, hm⟩ =>
    match rest with
    | .assign P (.op (.map .insert) [r, .var k, x]) => do
      let names := ts.map (·.1)
      let ⟨hP⟩ ← Checked.all (indexedBy? names) P.path
      let ⟨hr⟩ ← matching (sameExpr r P.read) "place"
      if hk : k ∈ names then
        let t ← through? names x _ _ (.entry hP hk)
        have hm : m = Expr.lets ts (.letIn v σ e (t.store t.written)) := by rw [hm, hr, ← t.eq]; rfl
        match hw : t.written with
        | .var v' =>
          let ⟨hv⟩ ← matching (same v' v) "value"
          return ⟨by rw [hm, hw, hv]; exact .assign t.entry⟩
        | .op o [r', .var v'] =>
          let ⟨hv⟩ ← matching (same v' v) "value"
          let ⟨hr'⟩ ← matching (sameExpr r' t.read) "part"
          let ⟨ho⟩ ← assignOp? o
          return ⟨by rw [hm, hw, hv, hr']; exact .compound t.entry ho⟩
        | _ => throw "an assignment through a map's element that writes another value"
      else throw "the key of an assignment through a map's element is no temporary"
    | _ => .error "no assignment through a map's element"

/-! ## Every form of a shape -/

/-- That the meaning of a form has its shape. -/
def shaped? : (k : Form) → (m : Expr) → Checked (k.Shaped m)
  | .compound, m => compound? m
  | .intFloat, .op (.float k n false 0) [] => do let ⟨h⟩ ← represents? k n; return ⟨k, n, rfl, h⟩
  | .optionField, m => do let ⟨(f, e), h⟩ ← throughOption? m; return ⟨f, e, h⟩
  | .update, m => update? m
  | .element, m => element? m
  | .viewIndex, .index (.op .copy [v]) i => .ok ⟨v, i, rfl⟩
  | _, _ => .error "a form without its shape"

end Stilt.Check
