import Stilt.Counts.Translate.Funs

/-!
# The code of an expression

`comp` gives the instructions of an expression, when it has the type that is expected of it, and
`compile` those of a program.
-/

namespace Stilt

namespace Counts

namespace Translate

variable (D : Known)

variable (F : Fn)

mutual

/-- The code of an expression of the type `τ` at the place `pc`, which leaves its value in the
register `r`. `l` are the places where a `break` and a `continue` go. -/
def comp : Expr → Ty → Slots → Nat → Exits → Nat → Option (List Instr)
  | .var x, τ, Γ, r, _, _ | .move x, τ, Γ, r, _, _ => do
    let s ← Γ.lookup x
    ensure (alike s.type τ = true) (some [.copy r s.reg])
  | .int k, τ, _, r, _, _ => ensure (fits τ k = true) (some [.num r (.ofInt k)])
  | .bool b, τ, _, r, _, _ => ensure (τ = .bool) (some [.num r (if b then 1 else 0)])
  | .unit, τ, _, r, _, _ => ensure (τ = .unit) (some [.num r 0])
  | .record R args es, τ, Γ, r, l, pc => do
    let (_, fs) ← fieldsOf D (.record R args)
    let c ← compFields es fs Γ r l pc
    let xs ← fs.mapM fun f => (es.findIdx? (·.1 == f.1)).map (r + ·)
    ensure (τ = .record R args ∧ (fs.map (·.1)).Nodup)
      (some (c ++ .node r xs :: clears r es.length))
  | .variant T args C es, τ, Γ, r, l, pc => do
    let (k, τs) ← ctorAt D (.variant T args) C
    let c ← comps es τs Γ (r + 1) l (pc + 1)
    ensure (τ = .variant T args) (some (.num r (.ofNat k) :: c ++
      .node r (List.range' r (es.length + 1)) :: clears r es.length))
  | .list σ es, τ, Γ, r, l, pc => do
    let c ← comps es (List.replicate es.length σ) Γ r l pc
    ensure (τ = .list σ) (some (c ++ OpCode.instrs r es.length .node))
  | .op o es, τ, Γ, r, l, pc =>
    match lenAt D o es Γ with
    | some p => ensure (τ = .i64) (some [.len r p])
    | none => do
      let (τs, i) ← opSig D o (guesses D es Γ) τ
      let c ← comps es τs Γ r l pc
      some (c ++ i.instrs r es.length)
  | .index e i, τ, Γ, r, l, pc =>
    match readAt e i τ Γ with
    | some p => do
      let b ← comp i .i64 Γ r l pc
      some (b ++ [.part r p r])
    | none => do
      let a ← comp e (.list τ) Γ r l pc
      let b ← comp i .i64 Γ (r + 1) l (pc + a.length)
      some (a ++ b ++ [.part r r (r + 1)])
  | .field e f, τ, Γ, r, l, pc => do
    let (k, φ) ← fieldAt D (guess D e Γ) f
    let a ← comp e (guess D e Γ) Γ r l pc
    ensure (φ = τ) (some (a ++ [.num (r + 1) (.ofNat k), .part r r (r + 1)]))
  | .letIn x σ e b, τ, Γ, r, l, pc => do
    let a ← comp e σ Γ r l pc
    let c ← comp b τ ((x, ⟨r, σ⟩) :: Γ) (r + 1) l (pc + a.length)
    some (a ++ c ++ [.move r (r + 1)])
  | .varIn x σ e b, τ, Γ, r, l, pc => do
    let a ← comp e σ Γ r l pc
    let c ← comp b τ ((x, ⟨r, σ⟩) :: Γ) (r + 1) l (pc + a.length)
    some (a ++ c ++ [.move r (r + 1)])
  | .assign ⟨x, path⟩ e, τ, Γ, r, l, pc => do
    let s ← Γ.lookup x
    let (a, σ) ← compPath path s.type Γ r l pc
    let b ← comp e σ Γ (r + path.length) l (pc + a.length)
    ensure (τ = .unit) (some (a ++ b ++
      store path.length s.reg r (r + path.length) (r + path.length + 1) ++
      .num r 0 :: clears r path.length))
  | .seq e b, τ, Γ, r, l, pc => do
    let a ← comp e (guess D e Γ) Γ r l pc
    let c ← comp b τ Γ r l (pc + a.length)
    some (a ++ c)
  | .if c _ a b, τ, Γ, r, l, pc => do
    let cc ← comp c .bool Γ r l pc
    let cb ← comp b τ Γ r l (pc + cc.length + 1)
    let ca ← comp a τ Γ r l (pc + cc.length + 1 + cb.length + 1)
    some (cc ++ [.branch r (pc + cc.length + 1 + cb.length + 1)] ++ cb ++
      [.jump (pc + cc.length + 1 + cb.length + 1 + ca.length)] ++ ca)
  | .match e _ arms, τ, Γ, r, l, pc => do
    let a ← comp e (guess D e Γ) Γ r l pc
    let b ← compArms arms (guess D e Γ) τ Γ r l (pc + a.length)
    some (a ++ b)
  -- A `continue` goes to the first instruction, and a `break` to the second. A `loop` that gives
  -- another type than `()` has no `break`.
  | .while c b, τ, Γ, r, l, pc => do
    let cc ← comp c .bool Γ r l (pc + 2)
    let cb ← comp b (guess D b Γ) Γ r (some (pc + 1), some pc) (pc + 2 + cc.length + 2)
    let e := pc + 2 + cc.length + 2 + cb.length + 1
    ensure (τ = .unit) (some ([.jump (pc + 2), .jump e] ++ cc ++
      [.branch r (pc + 2 + cc.length + 2), .jump e] ++ cb ++ [.jump pc] ++ [.num r 0]))
  | .loop b, τ, Γ, r, _, pc => do
    let cb ← comp b (guess D b Γ) Γ r (ensure (τ = .unit) (some (pc + 1)), some pc) (pc + 2)
    some ([.jump (pc + 2), .jump (pc + 2 + cb.length + 1)] ++ cb ++ [.jump pc] ++ [.num r 0])
  | .for x σ e b, τ, Γ, r, l, pc => do
    let a ← comp e (.list σ) Γ r l pc
    let q := pc + a.length + 2
    let cb ← comp b (guess D b ((x, ⟨r + 3, σ⟩) :: Γ)) ((x, ⟨r + 3, σ⟩) :: Γ) (r + 4)
      (some (q + 1), some q) (q + 7)
    ensure (τ = .unit) (some (a ++ [.len (r + 2) r, .num (r + 1) (.ofInt (-1))] ++
      (turnHead q (q + 7 + cb.length + 1) r ++ cb ++ [.jump q]) ++ .num r 0 :: clears r 3))
  | .break, _, _, _, l, _ => l.1.map fun q => [.jump q]
  | .continue, _, _, _, l, _ => l.2.map fun q => [.jump q]
  | .return e, _, Γ, r, l, pc => do
    let a ← comp e F.ret Γ r l pc
    some (a ++ [.ret (r :: F.outs)])
  | .try e, τ, Γ, r, l, pc => comp e τ Γ r l pc
  | .form _ e, τ, Γ, r, l, pc => comp e τ Γ r l pc
  | .fnRef f [] [], τ, _, r, _, _ => do
    let (k, d) ← fnAt D f
    ensure (fnParts τ = some (d.params.map Param.sig, d.result) ∧ k < most)
      (some [.num r (.ofNat k), .node r [r]])
  | .closure ps σ ρ b, τ, Γ, r, _, _ => do
    let k ← lamAt D (lamIn ps σ ρ b Γ).1
    let cs := (lamIn ps σ ρ b Γ).2
    ensure (fnParts τ = some (ps.map Param.sig, σ) ∧ k + 1 < most ∧ cs.length < most)
      (some (.num r (.ofNat (k + 1)) :: copies (cs.map (·.2.reg)) (r + 1) ++
        .node r (List.range' r (cs.length + 1)) :: clears r cs.length))
  | .call e args _, τ, Γ, r, l, pc =>
    match named D e with
    | some (k, d) => do
      let (a, xs, ios) ← compArgs args d.params Γ r l pc
      ensure ((d.result = τ ∨ d.result = .never) ∧ ios.Nodup)
        (some (a ++ [.call k xs (r :: ios)]))
    | none => do
      let a ← comp e (guess D e Γ) Γ r l pc
      let (ps, σ) ← fnParts (guess D e Γ)
      let (b, xs, ios) ← compArgs args (paramsOf ps) Γ (r + 1) l (pc + a.length)
      let t := r + 1 + ps.length
      let q := pc + a.length + b.length + 2
      let en := q + (dispatch r t xs ios 0 (callees D ps σ) q).length
      ensure ((σ = τ ∨ σ = .never) ∧ ios.Nodup ∧ D.codes.length < most)
        (some (a ++ b ++ [.num t 0, .part t r t] ++ dispatch r t xs ios en (callees D ps σ) q ++
          [.move r (r + 1)]))
  | _, _, _, _, _, _ => none

/-- The code of expressions, whose values are left in the registers from `r` on. -/
def comps : List Expr → List Ty → Slots → Nat → Exits → Nat → Option (List Instr)
  | [], [], _, _, _, _ => some []
  | e :: es, τ :: τs, Γ, r, l, pc => do
    let a ← comp e τ Γ r l pc
    let b ← comps es τs Γ (r + 1) l (pc + a.length)
    some (a ++ b)
  | _, _, _, _, _, _ => none

/-- The code of a record literal's fields, in the order they are written, whose types `fs`
gives. -/
def compFields : List (Name × Expr) → List (Name × Ty) → Slots → Nat → Exits → Nat →
    Option (List Instr)
  | [], _, _, _, _, _ => some []
  | (f, e) :: es, fs, Γ, r, l, pc => do
    let τ ← fs.lookup f
    let a ← comp e τ Γ r l pc
    let b ← compFields es fs Γ (r + 1) l (pc + a.length)
    some (a ++ b)

/-- The code of the positions on the way to a part of a value of the type `σ`, which are left in the
registers from `r` on, with the part's type. -/
def compPath : List Projection → Ty → Slots → Nat → Exits → Nat →
    Option (List Instr × Ty)
  | [], σ, _, _, _, _ => some ([], σ)
  | .field f :: path, σ, Γ, r, l, pc => do
    let (k, φ) ← fieldAt D σ f
    let (b, τ) ← compPath path φ Γ (r + 1) l (pc + 1)
    some (.num r (.ofNat k) :: b, τ)
  | .index i :: path, .list σ, Γ, r, l, pc => do
    let a ← comp i .i64 Γ r l pc
    let (b, τ) ← compPath path σ Γ (r + 1) l (pc + a.length)
    some (a ++ b, τ)
  | _, _, _, _, _, _ => none

/-- The code of the arms of a `match` on the value of the type `σ` in the register `r`. An arm whose
pattern doesn't match goes to the second instruction, which goes to the next arm. -/
def compArms : List Arm → Ty → Ty → Slots → Nat → Exits → Nat → Option (List Instr)
  | [], _, _, _, _, _, _ => some []
  | ⟨p, xs, none, body⟩ :: arms, σ, τ, Γ, r, l, pc => do
    let (c, ts) ← pat D p σ r (r + 1) (r + 1 + xs.length) (pc + 2) (pc + 1)
    let b ← comp body τ (binds xs ts (r + 1) Γ) (r + 1 + xs.length) l (pc + 2 + c.length + 1)
    let next := pc + 2 + c.length + 1 + b.length + 1 + xs.length + 1
    let rest ← compArms arms σ τ Γ r l next
    ensure (ts.length = xs.length) (some ([.jump (pc + 2), .jump next] ++ c ++ [.num r 0] ++ b ++
      [.move r (r + 1 + xs.length)] ++ clears r xs.length ++ [.jump (next + rest.length)] ++ rest))
  | _, _, _, _, _, _, _ => none

/-- The code of a call's arguments, the registers that it passes, and those of its `inout` ones. A
value is left in the register of its position, from `r` on. -/
def compArgs : List Arg → List Param → Slots → Nat → Exits → Nat →
    Option (List Instr × List Nat × List Nat)
  | [], [], _, _, _, _ => some ([], [], [])
  | .value e :: as, p :: ps, Γ, r, l, pc => do
    let a ← comp e p.type Γ r l pc
    let (b, xs, ios) ← compArgs as ps Γ (r + 1) l (pc + a.length)
    some (a ++ b, r :: xs, ios)
  | .inout ⟨x, []⟩ :: as, p :: ps, Γ, r, l, pc => do
    let q ← direct (.var x) p.type Γ
    let (b, xs, ios) ← compArgs as ps Γ (r + 1) l pc
    some (b, q :: xs, q :: ios)
  | _, _, _, _, _, _ => none

end

/-- The code of a function: what it captured is in its first registers, then its parameters. It
returns its value and what its `inout` parameters hold. -/
def compLam (L : Lam) : Option (List Instr) := do
  let m := L.caps.length
  let c ← comp D ⟨outsOf L.params m, L.result⟩ L.body L.result
    (slotsOf L.params m (capSlots L.caps 0)) (m + L.params.length) (none, none) 0
  ensure (L.params.map (·.name)).Nodup
    (some (c ++ [.ret ((m + L.params.length) :: outsOf L.params m)]))

/-! ## The closure literals of a program -/

mutual

/-- The functions of the closure literals in an expression, among these slots, whose registers
don't matter. `comp` looks each literal up among them. -/
def lamsOf : Expr → Slots → List Lam
  | .closure ps σ ρ b, Γ =>
    let L := (lamIn ps σ ρ b Γ).1
    L :: lamsOf b (slotsOf ps 0 (capSlots L.caps 0))
  | .letIn x σ e b, Γ | .varIn x σ e b, Γ | .for x σ e b, Γ =>
    lamsOf e Γ ++ lamsOf b ((x, ⟨0, σ⟩) :: Γ)
  | .seq a b, Γ | .while a b, Γ | .index a b, Γ => lamsOf a Γ ++ lamsOf b Γ
  | .if c _ a b, Γ => lamsOf c Γ ++ lamsOf a Γ ++ lamsOf b Γ
  | .match e _ arms, Γ => lamsOf e Γ ++ lamsOfArms arms (guess D e Γ) Γ
  | .record _ _ fs, Γ => lamsOfFields fs Γ
  | .variant _ _ _ es, Γ | .list _ es, Γ | .op _ es, Γ => lamsOfAll es Γ
  | .call f as _, Γ => lamsOf f Γ ++ lamsOfArgs as Γ
  | .assign ⟨_, path⟩ e, Γ => lamsOfPath path Γ ++ lamsOf e Γ
  | .field e _, Γ | .loop e, Γ | .return e, Γ | .try e, Γ | .form _ e, Γ => lamsOf e Γ
  | _, _ => []

def lamsOfAll : List Expr → Slots → List Lam
  | [], _ => []
  | e :: es, Γ => lamsOf e Γ ++ lamsOfAll es Γ

def lamsOfFields : List (Name × Expr) → Slots → List Lam
  | [], _ => []
  | (_, e) :: es, Γ => lamsOf e Γ ++ lamsOfFields es Γ

def lamsOfArgs : List Arg → Slots → List Lam
  | [], _ => []
  | .value e :: as, Γ => lamsOf e Γ ++ lamsOfArgs as Γ
  | .inout _ :: as, Γ => lamsOfArgs as Γ

def lamsOfPath : List Projection → Slots → List Lam
  | [], _ => []
  | .index e :: ps, Γ => lamsOf e Γ ++ lamsOfPath ps Γ
  | .field _ :: ps, Γ => lamsOfPath ps Γ

def lamsOfArms : List Arm → Ty → Slots → List Lam
  | [], _, _ => []
  | ⟨p, xs, _, b⟩ :: arms, σ, Γ =>
    lamsOf b (binds xs (((pat D p σ 0 0 0 0 0).map (·.2)).getD []) 0 Γ) ++ lamsOfArms arms σ Γ

end

/-- What the translation of a program knows. The table of closures is filled before any is looked
up in it, and `guess` reads the declarations alone. -/
def known (p : Program) : Known :=
  let D : Known := ⟨p.decls, []⟩
  ⟨p.decls, lamsOf D p.main [] ++
    p.decls.fns.flatMap fun d => lamsOf D d.body (slotsOf d.params 0 [])⟩

/-- The machine's program for a program of the calculus: `main`, then each of its functions.

It refuses these programs, which `Program.check` may accept:
* those that raise, handle an effect or perform one, with `print` apart, or write to the standard
  error;
* those with methods called through a trait;
* those that call a function with type parameters or row parameters;
* those with floats, maps, sets, `Shared` or views, or that read a value parameter;
* those that slice or sort a list, or insert to one or remove from one elsewhere than at its end;
* those with a `match` that has a guard, or a pattern of a list;
* those that pass a part of a variable to an `inout` parameter.

It refuses them even in a function that nothing calls. It also refuses a program that doesn't have
its types, as far as `comp` checks them, since the machine doesn't tell `()` from 0. -/
def compile (p : Program) : Option Prog := do
  let m ← comp (known p) ⟨[], .unit⟩ p.main .unit [] 0 (none, none) 0
  let fs ← (known p).codes.mapM (compLam (known p))
  some ((m ++ [.ret [0]]) :: fs)

end Translate

end Counts

end Stilt
