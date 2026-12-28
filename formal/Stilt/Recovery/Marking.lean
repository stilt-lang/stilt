import Stilt.Recovery.Types

/-!
# Checking a program with mistakes

A checker for a part of the language that gives every expression a type, whatever mistakes the
expression has, and goes on around each of them. What fails to check has the error type, and the
checker lists the diagnostics it finds on the way: errors of names and types, those of the
analyses of marking and exhaustiveness, and warnings, each with its place.

It covers literals, bindings with or without a written type, fields, calls of functions and
methods, an operator, an interpolation, `if`, `match` over the variants of a type, `raise`,
`try` and `catch`. Its inference is bidirectional: a type comes from what is written or from
what surrounds an expression, never from a later statement. It leaves out generics, closures,
loops, modes and every pattern but a variant with names. That a body in which it finds nothing
is well typed in the calculus is not proved here.

The module is about what the diagnostics are. Which of them are reported is in
`Stilt.Recovery.Report`.
-/

namespace Stilt.Recovery

/-! ## Diagnostics -/

/-- The codes of the diagnostics that the checker gives, a part of the registry's. -/
inductive Code where
  /-- E0207, a local named after an imported module. -/
  | moduleName
  /-- E0210, a primitive type name used as a name. -/
  | primitiveName
  /-- E0211, an unknown name. -/
  | unknownName
  /-- E0311, mismatched types. -/
  | mismatch
  /-- E0312, a type that can't be inferred. -/
  | undecided
  /-- E0313, no such field. -/
  | noField
  /-- E0314, no such method. -/
  | noMethod
  /-- E0315, a wrong number of arguments. -/
  | arity
  /-- E0317, an operator not defined on a type. -/
  | noOperator
  /-- E0318, an unsatisfied bound. -/
  | bound
  /-- E0320, a literal out of range. -/
  | range
  /-- E0322, a value that a statement leaves unused. -/
  | unused
  /-- E0329, patterns that don't cover every value. -/
  | uncovered
  /-- E0502, an effect that doesn't fit the row. -/
  | effect
  /-- E0503, two error types. -/
  | twoErrors
  /-- E0505, a raising call without `try`. -/
  | unmarked
  /-- W0301, an unreachable arm. -/
  | unreachable
  /-- W0500, a `try` with nothing to mark. -/
  | nothingToMark
  deriving DecidableEq, Repr

/-- A diagnostic of a body: where it is, its code, and the name it is about, for a code that a
body reports once for each name. -/
structure Diag where
  pos : Nat
  code : Code
  about : Name := ""
  deriving DecidableEq, Repr

/-! ## Declarations, as the rest of a program sees them -/

/-- What a name stands for: nothing, a declaration whose every use has the error type, or a
declaration. -/
inductive Found (α : Type) where
  | missing
  | broken
  | found (a : α)

/-- A function's signature. A part of it that has an error is the error type. -/
structure Sig where
  params : List ETy
  result : ETy
  raises : Option ETy := none

/-- What the declarations of a program give its bodies. -/
structure Env where
  fn : Name → Found Sig
  const : Name → Found ETy
  type : Name → Found ETy
  /-- The fields of a record type. -/
  fields : Name → Found (List (Name × ETy))
  /-- The variants of a variant type, with their payloads. -/
  variants : Name → Found (List (Name × List ETy))
  method : Name → Name → Found Sig
  /-- Whether a declared type implements `Show`. -/
  shows : Name → Bool
  /-- The error of binding a name that no binding may have: a primitive type name, or the name
  of an imported module. -/
  clash : Name → Option Code

/-! ## Programs -/

/-- A type as a body writes it, by names. -/
inductive TyExpr where
  | known (t : ETy)
  | name (p : Nat) (T : Name)
  | list (t : TyExpr)

mutual

/-- An expression. Each form has the place at which a diagnostic about it is. -/
inductive Src where
  | int (p : Nat) (n : Int)
  | bool (p : Nat) (b : Bool)
  | str (p : Nat) (s : String)
  | unit (p : Nat)
  /-- `[]`, whose element type only its place gives. -/
  | nil (p : Nat)
  | var (p : Nat) (x : Name)
  | field (p : Nat) (e : Src) (f : Name)
  | add (p : Nat) (a b : Src)
  /-- `"{e}"`, which needs a type that implements `Show`. -/
  | interp (p : Nat) (e : Src)
  | call (p : Nat) (f : Name) (args : Args)
  | method (p : Nat) (e : Src) (m : Name) (args : Args)
  | letIn (p : Nat) (x : Name) (ann : Option TyExpr) (e body : Src)
  | seq (p : Nat) (a b : Src)
  | ite (p : Nat) (c a b : Src)
  | raise (p : Nat) (e : Src)
  | tryE (p : Nat) (e : Src)
  /-- `try e catch x => h`. -/
  | catchE (p : Nat) (e : Src) (x : Name) (h : Src)
  | matchE (p : Nat) (e : Src) (arms : Arms)

/-- The arguments of a call. -/
inductive Args where
  | nil
  | cons (e : Src) (rest : Args)

/-- The arms of a `match`, each a variant with names for its payload. -/
inductive Arms where
  | nil
  | cons (q : Nat) (C : Name) (xs : List Name) (body : Src) (rest : Arms)

end

/-- The place of an expression. -/
def Src.pos : Src → Nat
  | .int p _ | .bool p _ | .str p _ | .unit p | .nil p | .var p _ | .field p _ _ | .add p _ _
  | .interp p _ | .call p _ _ | .method p _ _ _ | .letIn p _ _ _ _ | .seq p _ _ | .ite p _ _ _
  | .raise p _ | .tryE p _ | .catchE p _ _ _ | .matchE p _ _ => p

def Args.length : Args → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1

/-- The variants that the arms name. -/
def Arms.names : Arms → List Name
  | .nil => []
  | .cons _ C _ _ rest => C :: rest.names

/-! ## The checker -/

/-- What checking an expression gives: its type, the places where it may raise with what each
raises, and the diagnostics in it. -/
structure Res where
  type : ETy
  sites : List (Nat × ETy)
  diags : List Diag

/-- The result of an expression at `p`: one of the error type may raise the error type. -/
def Res.at (p : Nat) (t : ETy) (sites : List (Nat × ETy)) (ds : List Diag) : Res :=
  ⟨t, sites ++ (if t = .err then [(p, .err)] else []), ds⟩

/-- A result against the type its place expects: a type that doesn't fit is a diagnostic `c` at
the expression, whose place goes on with the type it expected. -/
def Res.against (c : Code) (w : Option ETy) (p : Nat) (r : Res) : Res :=
  match w with
  | none => r
  | some t => ⟨t, r.sites, r.diags ++ (if r.type.fits t then [] else [⟨p, c, ""⟩])⟩

/-- What the next branch must give, when the branches so far give a value of type `t`. -/
def nextWant (w : Option ETy) (t : ETy) : Option ETy :=
  match w with
  | some u => some u
  | none => if t = .never then none else some t

/-- A type that a body writes, with the names in it that resolve to nothing. -/
def Env.resolve (E : Env) : TyExpr → ETy × List Diag
  | .known t => (t, [])
  | .name p T =>
    match E.type T with
    | .missing => (.err, [⟨p, .unknownName, T⟩])
    | .broken => (.err, [])
    | .found t => (t, [])
  | .list t => (.list (E.resolve t).1, (E.resolve t).2)

/-- The type of a binding of `x` to a value of type `t`: a name that no binding may have is a
diagnostic at each such binding, and has the error type wherever it is used
(errors.primitive-type-bindings). -/
def Env.binding (E : Env) (p : Nat) (x : Name) (t : ETy) : ETy × List Diag :=
  match E.clash x with
  | some c => (.err, [⟨p, c, ""⟩])
  | none => (t, [])

/-- The fields of a type, which only a record has; the error type has every field. -/
def Env.fieldsOf (E : Env) : ETy → Found (List (Name × ETy))
  | .err => .broken
  | .record R => E.fields R
  | _ => .missing

/-- The variants of a type, which only a variant type has. -/
def Env.variantsOf (E : Env) : ETy → Found (List (Name × List ETy))
  | .err => .broken
  | .variant T => E.variants T
  | _ => .missing

/-- The method `m` of a type; the error type has every method. -/
def Env.methodOf (E : Env) (m : Name) : ETy → Found Sig
  | .err => .broken
  | .record R | .variant R => E.method R m
  | _ => .missing

/-- Whether a type implements `Show`; the error type satisfies every bound. -/
def Env.showable (E : Env) : ETy → Bool
  | .list t => E.showable t
  | .record R | .variant R => E.shows R
  | _ => true

/-- The types that a call expects of its arguments, one after the other. -/
def wantsOf : Found Sig → List ETy
  | .found s => s.params
  | _ => []

/-- What a call at `p` gives, whose arguments gave `r`, and whose callee is `c`. The
diagnostic of a callee that names nothing is `d`, and `marked` says whether a `try` holds the
call. A callee with an error may raise the error type, and so may its result. -/
def callRes (p : Nat) (c : Found Sig) (d : Diag) (marked : Bool) (n : Nat) (r : Res) : Res :=
  match c with
  | .missing => .at p .err (r.sites ++ [(p, .err)]) (r.diags ++ [d])
  | .broken => .at p .err (r.sites ++ [(p, .err)]) r.diags
  | .found s =>
    .at p s.result (r.sites ++ s.raises.toList.map (p, ·))
      (r.diags ++ (if n = s.params.length then [] else [⟨p, .arity, ""⟩]) ++
        (if s.raises.all (· = .err) || marked then [] else [⟨p, .unmarked, ""⟩]))

/-- The type that a `catch` handles, from the places where its operand may raise: the error
type if one of them raises it, and otherwise what the first raises. -/
def caught (sites : List (Nat × ETy)) : ETy :=
  if sites.any (·.2 = .err) then .err else (sites.head?.map Prod.snd).getD .never

/-- The places that raise a type other than `t`. -/
def twoErrors (t : ETy) (sites : List (Nat × ETy)) : List Diag :=
  sites.filterMap fun s => if s.2.fits t then none else some ⟨s.1, .twoErrors, ""⟩

/-- The types of the names of an arm for the variant `C`, and what is wrong with its pattern. -/
def payload (q : Nat) (cs : Found (List (Name × List ETy))) (C : Name) (n : Nat) :
    List ETy × List Diag :=
  match cs with
  | .missing => (List.replicate n .err, [⟨q, .mismatch, ""⟩])
  | .broken => (List.replicate n .err, [])
  | .found l =>
    match l.lookup C with
    | none => (List.replicate n .err, [⟨q, .unknownName, C⟩])
    | some ts => if ts.length = n then (ts, []) else (List.replicate n .err, [⟨q, .arity, ""⟩])

/-- An arm for a variant that an earlier arm handles is never reached. Nothing is known of the
variants of the error type, so none of its arms is unreachable. -/
def unreachable (q : Nat) (cs : Found (List (Name × List ETy))) (C : Name) (seen : List Name) :
    List Diag :=
  match cs with
  | .found _ => if C ∈ seen then [⟨q, .unreachable, ""⟩] else []
  | _ => []

/-- A `match` at `p` whose arms leave a variant out. Any arms cover the error type. -/
def uncovered (p : Nat) (cs : Found (List (Name × List ETy))) (names : List Name) : List Diag :=
  match cs with
  | .found l => if l.all (·.1 ∈ names) then [] else [⟨p, .uncovered, ""⟩]
  | _ => []

/-- The variables in scope, the newest first. -/
abbrev Scope := List (Name × ETy)

mutual

/-- Checks an expression in the scope `Γ`, where `w` is the type its place expects, if it
expects one, and `k` says whether a `try` around it marks its calls. -/
def check (E : Env) (Γ : Scope) (w : Option ETy) (k : Bool) : Src → Res
  | .int p n =>
    match w with
    | some .err => .at p .err [] []
    | some (.int i) => ⟨.int i, [], if i.Contains n then [] else [⟨p, .range, ""⟩]⟩
    | _ => ⟨.int .i64, [], if IntTy.i64.Contains n then [] else [⟨p, .range, ""⟩]⟩
  | .bool _ _ => ⟨.bool, [], []⟩
  | .str _ _ => ⟨.str, [], []⟩
  | .unit _ => ⟨.unit, [], []⟩
  | .nil p =>
    match w with
    | some .err => .at p .err [] []
    | some (.list t) => ⟨.list t, [], []⟩
    | _ => ⟨.list .err, [], [⟨p, .undecided, ""⟩]⟩
  | .var p x =>
    match Γ.lookup x with
    | some t => .at p t [] []
    | none =>
      match E.const x with
      | .missing => .at p .err [] [⟨p, .unknownName, x⟩]
      | .broken => .at p .err [] []
      | .found t => .at p t [] []
  | .field p e f =>
    let r := check E Γ none k e
    match E.fieldsOf r.type with
    | .missing => .at p .err r.sites (r.diags ++ [⟨p, .noField, ""⟩])
    | .broken => .at p .err r.sites r.diags
    | .found fs =>
      match fs.lookup f with
      | none => .at p .err r.sites (r.diags ++ [⟨p, .noField, ""⟩])
      | some t => .at p t r.sites r.diags
  | .add p a b =>
    let r := check E Γ w k a
    match r.type with
    | .err =>
      let s := (check E Γ (some .err) k b).against .mismatch (some .err) b.pos
      .at p .err (r.sites ++ s.sites) (r.diags ++ s.diags)
    | .int i =>
      let s := (check E Γ (some (.int i)) k b).against .mismatch (some (.int i)) b.pos
      .at p (.int i) (r.sites ++ s.sites) (r.diags ++ s.diags)
    | .never =>
      let s := (check E Γ (some (.int .i64)) k b).against .mismatch (some (.int .i64)) b.pos
      .at p (.int .i64) (r.sites ++ s.sites) (r.diags ++ s.diags)
    | _ =>
      let s := check E Γ none k b
      .at p .err (r.sites ++ s.sites) (r.diags ++ s.diags ++ [⟨p, .noOperator, ""⟩])
  | .interp p e =>
    let r := check E Γ none k e
    ⟨.str, r.sites, r.diags ++ (if E.showable r.type then [] else [⟨p, .bound, ""⟩])⟩
  | .call p f args =>
    callRes p (E.fn f) ⟨p, .unknownName, f⟩ k args.length
      (checkArgs E Γ k (wantsOf (E.fn f)) args)
  | .method p e m args =>
    let r := check E Γ none k e
    let s := checkArgs E Γ k (wantsOf (E.methodOf m r.type)) args
    callRes p (E.methodOf m r.type) ⟨p, .noMethod, ""⟩ k args.length
      ⟨.unit, r.sites ++ s.sites, r.diags ++ s.diags⟩
  | .letIn p x ann e body =>
    let t := ann.map E.resolve
    let r := (check E Γ (t.map Prod.fst) k e).against .mismatch (t.map Prod.fst) e.pos
    let b := E.binding p x r.type
    let s := check E ((x, b.1) :: Γ) w k body
    ⟨s.type, r.sites ++ s.sites, (t.map Prod.snd).getD [] ++ r.diags ++ b.2 ++ s.diags⟩
  | .seq _ a b =>
    let r := (check E Γ (some .unit) k a).against .unused (some .unit) a.pos
    let s := check E Γ w k b
    ⟨s.type, r.sites ++ s.sites, r.diags ++ s.diags⟩
  | .ite _ c a b =>
    let r := (check E Γ (some .bool) k c).against .mismatch (some .bool) c.pos
    let s := (check E Γ w k a).against .mismatch w a.pos
    let u := nextWant w s.type
    let v := (check E Γ u k b).against .mismatch u b.pos
    ⟨(nextWant u v.type).getD .never, r.sites ++ s.sites ++ v.sites,
      r.diags ++ s.diags ++ v.diags⟩
  | .raise p e =>
    let r := check E Γ none k e
    ⟨.never, r.sites ++ (if r.type = .never then [] else [(p, r.type)]), r.diags⟩
  | .tryE p e =>
    let r := check E Γ w true e
    ⟨r.type, r.sites, r.diags ++ (if r.sites = [] then [⟨p, .nothingToMark, ""⟩] else [])⟩
  | .catchE p e x h =>
    let r := (check E Γ w true e).against .mismatch w e.pos
    let b := E.binding p x (caught r.sites)
    let u := nextWant w r.type
    let s := (check E ((x, b.1) :: Γ) u k h).against .mismatch u h.pos
    ⟨(nextWant u s.type).getD .never, s.sites,
      r.diags ++ twoErrors (caught r.sites) r.sites ++
        (if r.sites = [] then [⟨p, .nothingToMark, ""⟩] else []) ++ b.2 ++ s.diags⟩
  | .matchE p e arms =>
    let r := check E Γ none k e
    let s := checkArms E Γ w k (E.variantsOf r.type) [] arms
    ⟨s.type, r.sites ++ s.sites, r.diags ++ s.diags ++ uncovered p (E.variantsOf r.type) arms.names⟩

/-- Checks the arguments of a call against the types it expects; one that it expects no type
for is checked against the error type. -/
def checkArgs (E : Env) (Γ : Scope) (k : Bool) (ts : List ETy) : Args → Res
  | .nil => ⟨.unit, [], []⟩
  | .cons e rest =>
    let r := (check E Γ (some (ts.headD .err)) k e).against .mismatch (some (ts.headD .err)) e.pos
    let s := checkArgs E Γ k ts.tail rest
    ⟨.unit, r.sites ++ s.sites, r.diags ++ s.diags⟩

/-- Checks the arms of a `match` over the variants `cs`, of which the arms before handle
`seen`. -/
def checkArms (E : Env) (Γ : Scope) (w : Option ETy) (k : Bool)
    (cs : Found (List (Name × List ETy))) (seen : List Name) : Arms → Res
  | .nil => ⟨w.getD .never, [], []⟩
  | .cons q C xs body rest =>
    let ts := payload q cs C xs.length
    let r := (check E (xs.zip ts.1 ++ Γ) w k body).against .mismatch w body.pos
    let s := checkArms E Γ (nextWant w r.type) k cs (C :: seen) rest
    ⟨s.type, r.sites ++ s.sites, ts.2 ++ unreachable q cs C seen ++ r.diags ++ s.diags⟩

end

/-! ## Functions -/

/-- A function: its parameters, its result and what it may raise, as the program sees them, its
body, and the place of its name. -/
structure FnSrc where
  pos : Nat
  params : List (Name × ETy)
  result : ETy
  raises : Option ETy := none
  body : Src

/-- What the raises of a body do beyond the row that its signature declares. -/
def rowDiags (declared : Option ETy) (sites : List (Nat × ETy)) : List Diag :=
  match declared with
  | none => sites.filterMap fun s => if s.2 = .err then none else some ⟨s.1, .effect, "raise"⟩
  | some t => twoErrors t sites

/-- Every diagnostic found in a function's body, in all of its phases. -/
def FnSrc.found (E : Env) (d : FnSrc) : List Diag :=
  let r := (check E d.params (some d.result) false d.body).against .mismatch (some d.result) d.pos
  r.diags ++ rowDiags d.raises r.sites

end Stilt.Recovery
