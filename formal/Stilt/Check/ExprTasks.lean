import Stilt.Check.ExprShapes
import Stilt.Typing

/-!
# The forms of tasks, of `par` and of iterators

That a form of the library is the code that `TaskForm` says it means, at the type of that code, and
that the program declares the library's types and functions as the model writes them. Each check reads
the names and the types that the form's code chooses off the expression, writes the code that the form
means with them, and compares the two.
-/

namespace Stilt.Check

variable (D : Decls)

/-! ## The library's types -/

/-- That a program declares a record of one type parameter with the fields that `fields` gives. -/
def libraryRecord? (R : Name) (fields : Name → List (Name × Ty)) :
    Checked (∃ r p, D.record? R = some r ∧ r.typeParams = [p] ∧ r.fields = fields p) :=
  match D.record? R with
  | none => .error s!"`{R}` isn't declared"
  | some r =>
    match hp : r.typeParams with
    | [p] => if hf : r.fields = fields p then .ok ⟨r, p, rfl, hp, hf⟩
      else .error s!"`{R}` isn't declared as the model writes it"
    | _ => .error s!"`{R}` isn't declared with one type parameter"

/-- That a program declares `Task<T>` as the model writes it. -/
def isTask? : Checked (D.IsTask taskName) := do
  let ⟨h⟩ ← libraryRecord? D taskName fun p => [("value", .param p)]
  return ⟨rfl, h⟩

/-- That a program declares `Scope<E>` as the model writes it. -/
def isScope? : Checked (D.IsScope scopeName) := do
  let ⟨h⟩ ← libraryRecord? D scopeName fun _ => []
  return ⟨rfl, h⟩

/-- That a program declares `Lazy<T>` as the model writes it. -/
def isLazy? : Checked (D.IsLazy lazyName) := do
  let ⟨h⟩ ← libraryRecord? D lazyName fun p => [("get", .fn [] (.param p) Row.pure)]
  return ⟨rfl, h⟩

/-- That a program declares `Iter<T>` as the model writes it. -/
def isIter? : Checked (D.IsIter iterName) := do
  let ⟨h⟩ ← libraryRecord? D iterName fun p => [("next", Ty.iterNext (.param p))]
  return ⟨rfl, h⟩

/-- That a type is the prelude's `Option<T>`, declared as the model writes it. -/
def isOption? (T : Name) : Checked (D.IsOption T) :=
  match ht : D.variant? T with
  | none => .error s!"`{T}` isn't declared"
  | some t =>
    match hp : t.typeParams with
    | [p] =>
      if h : T = optionName ∧ t.ctors = [("None", []), ("Some", [.param p])] then
        .ok ⟨h.1, t, p, ht, hp, h.2⟩
      else .error s!"`{T}` isn't the prelude's `Option`"
    | _ => .error s!"`{T}` isn't the prelude's `Option`"

/-! ## Tasks, scopes and lazy values -/

/-- The code that a form means and its type, with the form's rule. -/
abbrev Meant (k : Form) := { p : Expr × Ty // TaskForm D k p.1 p.2 }

/-- That a task's function has a row that a task may have. -/
def ofTask? (ρ : Row) : Checked ρ.OfTask :=
  if h : ρ.vars = [] ∧ ρ.effects = [] ∧ ρ.resume = none then .ok ⟨h⟩
  else .error s!"a task of a function that performs{rowText ρ}"

/-- What a form of tasks, scopes and lazy values means, from the names and the types that its code
`m`, of the type `υ`, chooses. -/
def taskMeant (υ : Ty) : (k : Form) → (m : Expr) → Except Reason (Meant D k)
  | .spawn, .letIn g (.fn [] τ ρ) f _ => do
    let ⟨hT⟩ ← isTask? D
    let ⟨hρ⟩ ← ofTask? ρ
    if hr : ρ.raise = none then return ⟨(_, _), .spawn (g := g) (f := f) (τ := τ) hT hρ hr⟩
    else throw "`task.spawn` of a function that raises"
  | .await, .letIn h (.record _ [τ]) t _ => do
    let ⟨hT⟩ ← isTask? D
    return ⟨(_, _), .await (h := h) (τ := τ) (t := t) hT⟩
  | .scope, .call f [.value (.record _ [E] _)] τ => do
    let ⟨hS⟩ ← isScope? D
    return ⟨(_, _), .scope (E := E) (f := f) (τ := τ) hS⟩
  | .scopeSpawn, .letIn r (.record _ [E]) s (.letIn g (.fn [] τ ρ) f _) => do
    let ⟨hS⟩ ← isScope? D
    let ⟨hT⟩ ← isTask? D
    let ⟨hρ⟩ ← ofTask? ρ
    return ⟨(_, _), .scopeSpawn (r := r) (E := E) (s := s) (g := g) (f := f) (τ := τ) hS hT hρ⟩
  | .async, .seq h b => .ok ⟨(.seq h b, υ), .async⟩
  | .lazyNew, .record _ [τ] [(_, f)] => do
    let ⟨hL⟩ ← isLazy? D
    return ⟨(_, _), .lazyNew (τ := τ) (f := f) hL⟩
  | .lazyGet, .letIn h (.record _ [τ]) l _ => do
    let ⟨hL⟩ ← isLazy? D
    return ⟨(_, _), .lazyGet (h := h) (τ := τ) (l := l) hL⟩
  | _, _ => .error "a form of tasks or lazy values without the code that it means"

/-! ## `par`, iterators and constants of traits -/

/-- What a form of `par`, of iterators or of a trait's constant means. -/
def libraryMeant : (k : Form) → (m : Expr) → Except Reason (Meant D k)
  | .parMap, .letIn n (.list T) xs (.letIn g (.fn _ U _) f
      (.varIn acc _ _ (.seq (.for x _ _ _) _))) =>
    .ok ⟨(_, _), .parMap (n := n) (g := g) (acc := acc) (x := x) (T := T) (U := U) (xs := xs) (f := f)⟩
  | .parEach, .letIn g (.fn [(_, T)] _ _) f (.for i _ _ (.call _ [.inout ⟨x, path⟩] _)) => do
    let ⟨hP⟩ ← Checked.all (indexedBy? []) path.dropLast
    return ⟨(_, _), .parEach (g := g) (i := i) (T := T) (f := f) (P := ⟨x, path.dropLast⟩) hP⟩
  | .parBoth, .letIn a (.fn _ A _) f (.letIn b (.fn _ B _) g _) =>
    .ok ⟨(_, _), .parBoth (a := a) (b := b) (A := A) (B := B) (f := f) (g := g)⟩
  | .parFold, .letIn n (.list T) xs (.letIn d _ e (.letIn g _ f
      (.if _ _ _ (.call (.fnRef F [] []) _ _)))) => do
    match D.fn? F with
    | none => .error s!"`{F}` is no function"
    | some ⟨_, _, _, [⟨_, _, .list T₀, _⟩, _], _, _, _, _⟩ =>
      let ⟨h⟩ ← declares? D F (FnDecl.foldTreeAt F T₀)
      return ⟨(_, _), .parFoldAt (n := n) (d := d) (g := g) (T := T) (xs := xs) (e := e) (f := f) h⟩
    | some _ => .error s!"`{F}` isn't the function of `par.fold`"
  | .parFold, .letIn n (.list T) xs (.letIn d _ e (.letIn g _ f _)) => do
    let ⟨hF⟩ ← declares? D foldTreeName FnDecl.foldTree
    return ⟨(_, _), .parFold (n := n) (d := d) (g := g) (T := T) (xs := xs) (e := e) (f := f) hF⟩
  | .iter .fold, .call (.fnRef F [] []) args τ => do
    let ⟨hI⟩ ← isIter? D
    let ⟨hO⟩ ← isOption? D optionName
    match D.fn? F with
    | some ⟨_, _, _, [⟨_, _, .record _ [T], _⟩, ⟨_, _, A, _⟩, _], _, ρ, _, _⟩ =>
      let ⟨hf⟩ ← declares? D F (FnDecl.iterFoldAt F T A ρ)
      return ⟨(_, _), .iter (.foldAt (args := args) (τ := τ) hI hO hf)⟩
    | _ => .error s!"`{F}` isn't the function of `Iter.fold`"
  | .iter f, .call (.fnRef _ ts rs) args τ => do
    let ⟨hI⟩ ← isIter? D
    let ⟨hO⟩ ← isOption? D optionName
    let ⟨hf⟩ ← declares? D f.name f.decl
    return ⟨(_, _), .iter (.call (ts := ts) (rs := rs) (args := args) (τ := τ) hI hO hf)⟩
  | _, _ => .error "a form of the library without the code that it means"

/-- That a form of the library means the expression `m`, of the type `τ`. -/
def taskForm? (k : Form) (m : Expr) (τ : Ty) : Checked (TaskForm D k m τ) :=
  match k with
  | .traitConst n =>
    match hc : D.const? n with
    | none => .error s!"`{n}` is no constant"
    | some c => do
      let ⟨h⟩ ← matching (sameExpr m c.value) "constant"
      return ⟨h ▸ .traitConst hc .value⟩
  | k => do
    let ⟨(m', τ'), h⟩ ← match k with
      | .parMap | .parEach | .parBoth | .parFold | .iter _ => libraryMeant D k m
      | _ => taskMeant D τ k m
    let ⟨hm⟩ ← matching (sameExpr m m') "code"
    let ⟨hτ⟩ ← matching (same τ τ') "type"
    return ⟨by rw [hm, hτ]; exact h⟩

end Stilt.Check
