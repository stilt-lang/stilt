import Stilt.Check.ExprParts

/-!
# The rules of data, functions and control flow

One function for each rule of `HasType`, which types an expression from the types that the checker
of the expressions inside gives its parts. `Stilt.Check.ExprForms` has the rules of effects, of
handlers and of forms.
-/

namespace Stilt.Check

variable {D : Decls} {scope : RowScope} (pairing : Pairing scope) (self : Infer D scope)
variable (Γ : Ctx) (fx : Effects) (want : Option Ty)

/-! ## Data -/

/-- An integer literal has the integer type wanted, `i64` when none is, or another that holds it. -/
def intType (n : Int) : Except Reason (Typed D scope Γ fx (.int n)) :=
  let tys := match want with
    | some (.int k) => [k]
    | _ => intTys
  match hk : tys.find? (fun k => decide (k.Contains n)) with
  | some k => .ok ⟨.int k, .int (by simpa using List.find?_some hk)⟩
  | none => .error s!"no integer type wanted holds {n}"

/-- A variable has the type of its binding. -/
def varType (x : Name) : Except Reason (Typed D scope Γ fx (.var x)) :=
  match hx : Γ.lookup x with
  | some ⟨τ, _⟩ => .ok ⟨τ, .var hx⟩
  | none => .error s!"`{x}` isn't in scope"

/-- A record literal gives each field of its record once. -/
def recordType (R : Name) (args : List Ty) (fields : List (Name × Expr)) :
    Except Reason (Typed D scope Γ fx (.record R args fields)) :=
  match hr : D.record? R with
  | none => .error s!"`{R}` is no record"
  | some r => do
    let ⟨hw⟩ ← Checked.all (wellFormed? scope) args
    if h : args.length = r.typeParams.length ∧ (fields.map Prod.fst).Perm (r.fields.map Prod.fst) then
      let ⟨hs⟩ ← fieldsFit self Γ fx (r.fieldsAt args) fields
      return ⟨_, .record hr h.1 hw h.2 hs⟩
    else throw s!"a literal of `{R}` that doesn't give each of its fields once"

/-- A variant's payload fits its declared types. -/
def variantType (T : Name) (args : List Ty) (C : Name) (payload : List Expr) :
    Except Reason (Typed D scope Γ fx (.variant T args C payload)) :=
  match ht : D.variant? T with
  | none => .error s!"`{T}` is no variant type"
  | some t =>
    match hc : (t.ctorsAt args).lookup C with
    | none => .error s!"`{T}` has no variant `{C}`"
    | some τs => do
      let ⟨hw⟩ ← Checked.all (wellFormed? scope) args
      if ha : args.length = t.typeParams.length then
        let ⟨hs⟩ ← exprsFit self Γ fx payload τs
        return ⟨_, .variant ht ha hw hc hs⟩
      else throw s!"`{T}` at another number of type arguments"

/-- The elements of a list literal fit the element type that it writes. -/
def listType (τ : Ty) (es : List Expr) : Except Reason (Typed D scope Γ fx (.list τ es)) := do
  let ⟨hw⟩ ← wellFormed? scope τ
  let ⟨hs⟩ ← exprsFit self Γ fx es (List.replicate es.length τ)
  return ⟨_, .list hw hs⟩

/-- An operation has the value type that its signature gives the types of its operands. -/
def opType (o : Op) (es : List Expr) : Except Reason (Typed D scope Γ fx (.op o es)) := do
  let ⟨σs, hs⟩ ← operands self Γ fx o want [] es
  let ⟨τ, h⟩ ← opType? D scope fx.row o want σs
  return ⟨τ, let ⟨_, ho, hf, hk, hb, hio⟩ := h; .op ho (hs.trans hf) hk hb hio⟩

/-- A view has the type that the signature of views gives the types of its operands. -/
def viewType (es : List Expr) : Except Reason (Typed D scope Γ fx (.view es)) := do
  let ⟨σs, hs⟩ ← operands self Γ fx .view want [] es
  let ⟨(τs, τ), ho⟩ ← signature? .view want σs
  let ⟨hf⟩ ← Checked.of (FitsAll σs τs) fun _ =>
    s!"a view of the types `({tysText σs})` where `({tysText τs})` are expected"
  return ⟨τ, .view ho (hs.trans hf)⟩

/-- A field has the type that the record, the tuple or the parameter's bound gives it. -/
def fieldType (e : Expr) (f : Name) : Except Reason (Typed D scope Γ fx (.field e f)) := do
  match ← self Γ fx none e with
  | ⟨.record R args, h⟩ =>
    match hr : D.record? R with
    | none => throw s!"`{R}` is no record"
    | some r =>
      match hf : (r.fieldsAt args).lookup f with
      | none => throw s!"`{R}` has no field `{f}`"
      | some τ =>
        if ha : args.length = r.typeParams.length then return ⟨τ, .field h hr ha hf⟩
        else throw s!"`{R}` at another number of type arguments"
  | ⟨.tuple τs, h⟩ =>
    match hf : (positions τs).lookup f with
    | none => throw s!"`{tyText (.tuple τs)}` has no element `{f}`"
    | some τ => return ⟨τ, .elem h hf⟩
  | ⟨.param P, h⟩ =>
    match hp : scope.types.find? (·.name == P) with
    | none => throw s!"`{P}` is no type parameter in scope"
    | some p =>
      match hf : p.fields.lookup f with
      | none => throw s!"no bound of `{P}` names the field `{f}`"
      | some τ =>
        have hn : p.name = P := by simpa using List.find?_some hp
        return ⟨τ, .boundField (List.mem_of_find?_eq_some hp) (hn ▸ h) hf⟩
  | ⟨σ, _⟩ => throw s!"`{tyText σ}` has no field `{f}`"

/-- An element of a list, at an `i64` index. -/
def indexType (e i : Expr) : Except Reason (Typed D scope Γ fx (.index e i)) := do
  match ← self Γ fx (want.map .list) e with
  | ⟨.list τ, h⟩ =>
    let ⟨hi⟩ ← fitting self Γ fx i .i64
    return ⟨τ, let ⟨_, hi, hf⟩ := hi; .index h hi hf⟩
  | ⟨σ, _⟩ => throw s!"`{tyText σ}` can't be indexed"

/-! ## Functions -/

/-- A use of a function, at type arguments that fit its parameters and rows for its row variables. -/
def fnRefType (f : Name) (types : List Ty) (rows : List Row) :
    Except Reason (Typed D scope Γ fx (.fnRef f types rows)) :=
  match hd : D.fn? f with
  | none => .error s!"`{f}` isn't declared"
  | some d => do
    let s := d.rowParams.zip rows
    if h : rows.length = d.rowParams.length ∧ d.type.InstantiableBy s ∧ ∀ ρ ∈ rows, ρ.resume = none then
      let ⟨hw⟩ ← wellFormed? scope ((d.type.substTys (d.typeArgs types)).substRows s)
      let ⟨hp⟩ ← passesOnPairs? pairing d s
      let ⟨ht⟩ ← typeArgsFit? D scope d.typeParams types
      return ⟨_, .fnRef hd h.1 h.2.1 h.2.2 hw hp ht⟩
    else throw s!"`{f}` at rows that its row variables can't take"

/-- `Trait.m` at a type that implements the trait. -/
def methodType (Tr m : Name) (τ : Ty) : Except Reason (Typed D scope Γ fx (.method Tr m τ)) :=
  match ht : D.trait? Tr with
  | none => .error s!"`{Tr}` is no trait"
  | some t =>
    match hm : t.methods.lookup m with
    | none => .error s!"`{Tr}` has no method `{m}`"
    | some _ => do
      let ⟨args, ha⟩ ← methodAt? D scope τ Tr
      let ⟨hw⟩ ← wellFormed? scope τ
      if h : τ.Closed ∧ args.length = t.params.length then
        return ⟨_, .method ht hm h.1 hw h.2 ha⟩
      else throw s!"`{Tr}.{m}` at `{tyText τ}`, or at another number of arguments of the trait"

/-- A closure literal, whose body is checked in its own row. -/
def closureType (ps : List Param) (result : Ty) (ρ : Row) (body : Expr) :
    Except Reason (Typed D scope Γ fx (.closure ps result ρ body)) := do
  let ⟨hw⟩ ← wellFormed? scope (.fn (ps.map Param.sig) result ρ)
  if h : (ps.map Param.name).Nodup ∧ ps.all (·.implicit.isNone) = true then
    let ⟨hb⟩ ← fitting self (Γ.freeze.params ps) ⟨ρ, fx.marked, false, result, false, false⟩ body result
    return ⟨_, let ⟨_, hb, hf⟩ := hb; .closure h.1 h.2 hw hb hf⟩
  else throw "a closure with two parameters of one name, or a non-escaping one"

/-- A call, whose arguments fit the callee's parameters and whose row the place allows. -/
def callType (callee : Expr) (args : List Arg) (result : Ty) :
    Except Reason (Typed D scope Γ fx (.call callee args result)) := do
  match ← self Γ fx none callee with
  | ⟨.fn ps r σ, h⟩ =>
    if hr : r = result then
      let ⟨ha⟩ ← argsFit self Γ fx args ps
      let ⟨hc⟩ ← callAllowed? pairing fx σ
      return ⟨result, .call (hr ▸ h) ha hc⟩
    else throw s!"a call that gives `{tyText r}`, written at `{tyText result}`"
  | ⟨σ, _⟩ => throw s!"`{tyText σ}` can't be called"

/-! ## Bindings and control flow -/

/-- A `let`, whose value fits the type that it writes. -/
def letType (x : Name) (τ : Ty) (init body : Expr) :
    Except Reason (Typed D scope Γ fx (.letIn x τ init body)) := do
  let ⟨hw⟩ ← wellFormed? scope τ
  let ⟨hi⟩ ← (fitting self Γ fx init τ).mapError fun why => s!"`{x}`: {why}"
  let ⟨σ, hb⟩ ← self (Γ.bind x ⟨τ, false⟩) fx want body
  return ⟨σ, let ⟨_, hi, hf⟩ := hi; .letIn hw hi hf hb⟩

/-- A `var`, whose value fits the type that it writes. -/
def varInType (x : Name) (τ : Ty) (init body : Expr) :
    Except Reason (Typed D scope Γ fx (.varIn x τ init body)) := do
  let ⟨hw⟩ ← wellFormed? scope τ
  let ⟨hi⟩ ← (fitting self Γ fx init τ).mapError fun why => s!"`{x}`: {why}"
  let ⟨σ, hb⟩ ← self (Γ.bind x ⟨τ, true⟩) fx want body
  return ⟨σ, let ⟨_, hi, hf⟩ := hi; .varIn hw hi hf hb⟩

/-- An assignment to a place that can be modified. -/
def assignType (p : Place) (e : Expr) : Except Reason (Typed D scope Γ fx (.assign p e)) := do
  let ⟨τ, hp⟩ ← placeFits self Γ fx p
  let ⟨he⟩ ← (fitting self Γ fx e τ).mapError fun why => s!"`{p.root} = …`: {why}"
  return ⟨.unit, let ⟨_, he, hf⟩ := he; .assign hp he hf⟩

/-- A statement, then the rest of its block. -/
def seqType (a b : Expr) : Except Reason (Typed D scope Γ fx (.seq a b)) := do
  let ⟨ha⟩ ← fitting self Γ fx a .unit
  let ⟨τ, hb⟩ ← self Γ fx want b
  return ⟨τ, let ⟨_, ha, hf⟩ := ha; .seq ha hf hb⟩

/-- An `if`, whose branches fit the type that it writes. -/
def ifType (c : Expr) (τ : Ty) (a b : Expr) : Except Reason (Typed D scope Γ fx (.if c τ a b)) := do
  let ⟨hw⟩ ← wellFormed? scope τ
  let ⟨hc⟩ ← fitting self Γ fx c .bool
  let ⟨ha⟩ ← fitting self Γ fx a τ
  let ⟨hb⟩ ← fitting self Γ fx b τ
  return ⟨τ, let ⟨_, hc, hfc⟩ := hc; let ⟨_, ha, hfa⟩ := ha; let ⟨_, hb, hfb⟩ := hb
    .if hw hc hfc ha hfa hb hfb⟩

/-- A `match`, whose arms cover the scrutinee's type and fit the type that it writes. -/
def matchType (e : Expr) (τ : Ty) (arms : List Arm) :
    Except Reason (Typed D scope Γ fx (.match e τ arms)) := do
  let ⟨hw⟩ ← wellFormed? scope τ
  let ⟨σ, he⟩ ← self Γ fx none e
  let ⟨hs⟩ ← armsFit self Γ fx σ τ arms
  let ⟨hx⟩ ← covers? D arms σ
  return ⟨τ, .match hw he hx hs⟩

/-- A `for` over a list. -/
def forType (x : Name) (τ : Ty) (e body : Expr) : Except Reason (Typed D scope Γ fx (.for x τ e body)) := do
  let ⟨hw⟩ ← wellFormed? scope τ
  let ⟨σ, he⟩ ← self Γ fx (some (.list τ)) e
  if hσ : σ = .list τ then
    let ⟨hb⟩ ← fitting self (Γ.bind x ⟨τ, false⟩) fx.inLoop body .unit
    return ⟨.unit, let ⟨_, hb, hf⟩ := hb; .for hw (hσ ▸ he) hb hf⟩
  else throw s!"a `for` over `{tyText σ}` that binds a `{tyText τ}`"

/-- A `while`. -/
def whileType (c body : Expr) : Except Reason (Typed D scope Γ fx (.while c body)) := do
  let ⟨hc⟩ ← fitting self Γ fx c .bool
  let ⟨hb⟩ ← fitting self Γ fx.inLoop body .unit
  return ⟨.unit, let ⟨_, hc, hfc⟩ := hc; let ⟨_, hb, hfb⟩ := hb; .while hc hfc hb hfb⟩

/-- A `loop`: of type `Never` when its body checks where no `break` may exit it, and `()`
otherwise. -/
def loopType (body : Expr) : Except Reason (Typed D scope Γ fx (.loop body)) :=
  match fitting self Γ { fx with continues := true, breaks := false } body .unit with
  | .ok ⟨h⟩ => .ok ⟨.never, let ⟨_, h, hf⟩ := h; .loopForever h hf⟩
  | .error _ => do
    let ⟨h⟩ ← fitting self Γ fx.inLoop body .unit
    return ⟨.unit, let ⟨_, h, hf⟩ := h; .loopBreaks h hf⟩

end Stilt.Check
