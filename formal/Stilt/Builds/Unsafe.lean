/-!
# What `unsafe` keeps together

An operation that C's rules govern stands only in an `unsafe` block (c.unsafe-operations).
`own_op`: so a function whose own code holds no block names no foreign function and reads no
address, which is what `without unsafe` gives (c.without-unsafe). A foreign function is a value too,
which a program may hand to a dependency. `run_granted`: even so, every C function that a run calls
is named in the own code of a package that may hold such blocks, the root or one that the manifest
grants `unsafe`, and so is every operation on an address (c.granting-unsafe).
-/

namespace Stilt

namespace Builds

namespace Unsafe

/-- An unsafe operation: a foreign function, or one of the operations of `std.c` on an address
(c.unsafe-operations). -/
inductive Op where
  | foreign (f : Nat)
  | read
  | write
  | readList
  | toStr
deriving DecidableEq

/-- An expression. A variable is named by how many are bound between its use and its binding. -/
inductive Tm where
  | num (n : Int)
  | var (i : Nat)
  | fn (g : Nat)
  /-- An unsafe operation, called where it stands in `app`, and elsewhere used as a value. -/
  | op (o : Op)
  | lam (b : Tm)
  | app (f a : Tm)
  /-- `unsafe because "…" { b }`. -/
  | block (b : Tm)

/-- The operations that stand in no `unsafe` block, each an E0436. `within` is whether the
expression stands in one: a closure in a block does, and so does a block (c.unsafe-because). -/
def Tm.outside (within : Bool) : Tm → List Op
  | .num _ | .var _ | .fn _ => []
  | .op o => if within then [] else [o]
  | .lam b => b.outside within
  | .app f a => f.outside within ++ a.outside within
  | .block b => b.outside true

/-- The fact `unsafe`: whether a function's own code holds a block, a closure's body included
(c.unsafe-and-foreign). -/
def Tm.holdsBlock : Tm → Bool
  | .num _ | .var _ | .fn _ | .op _ => false
  | .lam b => b.holdsBlock
  | .app f a => f.holdsBlock || a.holdsBlock
  | .block _ => true

/-- The operations that a function's own code names, in their order. -/
def Tm.ops : Tm → List Op
  | .num _ | .var _ | .fn _ => []
  | .op o => [o]
  | .lam b | .block b => b.ops
  | .app f a => f.ops ++ a.ops

/-- The fact `foreign`: the foreign functions that a function's own code names, in the order in
which it first names them (c.unsafe-and-foreign).

Missing from c.unsafe-and-foreign: the comments of `stilt show`, and its lists of lines. -/
def Tm.foreign (t : Tm) : List Nat :=
  (t.ops.filterMap fun | .foreign f => some f | _ => none).eraseDups

/-- **Code without a block names no unsafe operation**, when it has no E0436. -/
theorem own_op {t : Tm} (h : t.outside false = []) (hb : t.holdsBlock = false) : t.ops = [] := by
  induction t with
  | num | var | fn => rfl
  | op o => simp [Tm.outside] at h
  | lam b ih => exact ih h hb
  | app f a ihf iha =>
    simp only [Tm.outside, List.append_eq_nil_iff] at h
    simp only [Tm.holdsBlock, Bool.or_eq_false_iff] at hb
    simp only [Tm.ops, ihf h.1 hb.1, iha h.2 hb.2, List.append_nil]
  | block b => cases hb

/-- **`without unsafe` keeps C out of a function's own code**: a function that it accepts has
neither fact (c.without-unsafe).

Missing from c.without-unsafe: the errors' places, and the bodies that no limit holds. -/
theorem without_unsafe {t : Tm} (h : t.outside false = []) (hb : t.holdsBlock = false) :
    t.foreign = [] := by simp [Tm.foreign, own_op h hb]

/-! ## Runs -/

inductive Val where
  | num (n : Int)
  | fn (g : Nat)
  | op (o : Op)
  | clos (env : List Val) (b : Tm)

/-- What a run gives: a value, unless it ends without one, and the unsafe operations that it did, in
their order. -/
structure Out where
  value : Option Val
  did : List Op

/-- A run of an expression, with at most `n` steps inside one another. `body` gives each function's
code, that of a function of one parameter, and `c` what C gives for an operation. A program with an
error runs no operation outside a block, so an E0436 is not looked for here. -/
def eval (body : Nat → Tm) (c : Op → Val → Int) : Nat → List Val → Tm → Out
  | 0, _, _ => ⟨none, []⟩
  | n + 1, env, t =>
    match t with
    | .num k => ⟨some (.num k), []⟩
    | .var i => ⟨env[i]?, []⟩
    | .fn g => ⟨some (.fn g), []⟩
    | .op o => ⟨some (.op o), []⟩
    | .lam b => ⟨some (.clos env b), []⟩
    | .block b => eval body c n env b
    | .app f a =>
      let rf := eval body c n env f
      let ra := eval body c n env a
      let did := rf.did ++ ra.did
      match rf.value, ra.value with
      | some (.clos env' b), some v =>
          let r := eval body c n (v :: env') b
          ⟨r.value, did ++ r.did⟩
      | some (.fn g), some v =>
          let r := eval body c n [v] (body g)
          ⟨r.value, did ++ r.did⟩
      | some (.op o), some v => ⟨some (.num (c o v)), did ++ [o]⟩
      | _, _ => ⟨none, did⟩

/-- A value that holds no unsafe operation but those of `S`. -/
inductive Within (S : Op → Prop) : Val → Prop where
  | num (n : Int) : Within S (.num n)
  | fn (g : Nat) : Within S (.fn g)
  | op {o : Op} : S o → Within S (.op o)
  | clos {env : List Val} {b : Tm} : (∀ v ∈ env, Within S v) → (∀ o ∈ b.ops, S o) →
      Within S (.clos env b)

/-- **A run does only what the program's code names**: values bring no operation of their own. -/
theorem eval_within {S : Op → Prop} {body : Nat → Tm} (hbody : ∀ g, ∀ o ∈ (body g).ops, S o)
    (c : Op → Val → Int) (n : Nat) {env : List Val} {t : Tm} (henv : ∀ v ∈ env, Within S v)
    (ht : ∀ o ∈ t.ops, S o) :
    (∀ v, (eval body c n env t).value = some v → Within S v) ∧
      ∀ o ∈ (eval body c n env t).did, S o := by
  induction n generalizing env t with
  | zero => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ n ih =>
    cases t with
    | num k => exact ⟨(fun _ h => by cases h; exact .num k), (fun _ h => by cases h)⟩
    | var i => exact ⟨fun _ h => henv _ (List.mem_of_getElem? h), (fun _ h => by cases h)⟩
    | fn g => exact ⟨(fun _ h => by cases h; exact .fn g), (fun _ h => by cases h)⟩
    | op o =>
      exact ⟨(fun _ h => by cases h; exact .op (ht o List.mem_cons_self)), (fun _ h => by cases h)⟩
    | lam b => exact ⟨(fun _ h => by cases h; exact .clos henv ht), (fun _ h => by cases h)⟩
    | block b => exact ih henv ht
    | app f a =>
      obtain ⟨hvf, hdf⟩ := ih (t := f) henv fun o ho => ht o (List.mem_append_left _ ho)
      obtain ⟨hva, hda⟩ := ih (t := a) henv fun o ho => ht o (List.mem_append_right _ ho)
      have hdid : ∀ o ∈ (eval body c n env f).did ++ (eval body c n env a).did, S o :=
        fun o ho => (List.mem_append.1 ho).elim (hdf o) (hda o)
      simp only [eval]
      split
      · rename_i env' b v hf ha
        obtain ⟨henv', hb⟩ : (∀ v ∈ env', Within S v) ∧ ∀ o ∈ b.ops, S o := by
          cases hvf _ hf with | clos h₁ h₂ => exact ⟨h₁, h₂⟩
        obtain ⟨hv, hd⟩ := ih (env := v :: env') (t := b) (fun w hw =>
          (List.mem_cons.1 hw).elim (fun h => h ▸ hva _ ha) (henv' w)) hb
        exact ⟨hv, fun o ho => (List.mem_append.1 ho).elim (hdid o) (hd o)⟩
      · rename_i g v hf ha
        obtain ⟨hv, hd⟩ := ih (env := [v]) (t := body g) (fun w hw => by
          cases List.mem_singleton.1 hw; exact hva _ ha) (hbody g)
        exact ⟨hv, fun o ho => (List.mem_append.1 ho).elim (hdid o) (hd o)⟩
      · rename_i o v hf ha
        refine ⟨(fun _ h => by cases h; exact .num _), fun o' ho => ?_⟩
        rcases List.mem_append.1 ho with ho | ho
        · exact hdid o' ho
        · cases List.mem_singleton.1 ho
          cases hvf _ hf with | op h => exact h
      · exact ⟨(fun _ h => by cases h), hdid⟩

/-! ## Packages -/

/-- A program: each function's package and code. The root package is 0. -/
structure Program where
  package : Nat → Nat
  body : Nat → Tm

/-- What a manifest's check asks: a dependency whose own code holds a block is granted `unsafe`, or
it is E0608. The root needs no grant (c.granting-unsafe).

Missing from c.granting-unsafe: what the message names, the errors in the manifest itself, and a run
of a program that has the error. -/
def Granted (p : Program) (grants : Nat → Prop) : Prop :=
  ∀ g, (p.body g).holdsBlock = true → p.package g = 0 ∨ grants (p.package g)

/-- **No dependency runs C code that its user didn't grant**: each foreign function that a run
calls, and each operation on an address, is one that the root's own code names, or that of a
dependency which the manifest grants `unsafe`. So a dependency without the grant can call no more of
C than what such code hands it (c.granting-unsafe). -/
theorem run_granted {p : Program} {grants : Nat → Prop} (hp : ∀ g, (p.body g).outside false = [])
    (hg : Granted p grants) (c : Op → Val → Int) (n main : Nat) :
    ∀ o ∈ (eval p.body c n [.num 0] (p.body main)).did,
      ∃ g, o ∈ (p.body g).ops ∧ (p.body g).holdsBlock = true ∧
        (p.package g = 0 ∨ grants (p.package g)) := by
  have hbody : ∀ g, ∀ o ∈ (p.body g).ops, ∃ g, o ∈ (p.body g).ops ∧
      (p.body g).holdsBlock = true ∧ (p.package g = 0 ∨ grants (p.package g)) := by
    intro g o ho
    cases hb : (p.body g).holdsBlock with
    | true => exact ⟨g, ho, hb, hg g hb⟩
    | false => rw [own_op (hp g) hb] at ho; cases ho
  exact (eval_within hbody c n (fun v hv => by cases List.mem_singleton.1 hv; exact .num 0)
    (hbody main)).2

/-- **A program without a block does no unsafe operation**, whatever it calls. -/
theorem run_safe {p : Program} (hp : ∀ g, (p.body g).outside false = [])
    (hb : ∀ g, (p.body g).holdsBlock = false) (c : Op → Val → Int) (n main : Nat) :
    (eval p.body c n [.num 0] (p.body main)).did = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun o ho => ?_
  obtain ⟨g, _, h, _⟩ := run_granted (grants := fun _ => False) hp
    (fun g h => by rw [hb g] at h; cases h) c n main o ho
  rw [hb g] at h
  cases h

/-! ## Examples -/

/-- `fn root(x) { apply(unsafe because "…" { abs }) }` in the root, and in the dependency 1,
`fn apply(f) { f(-5) }`, which has neither fact. -/
def handed : Program where
  package g := g
  body
    | 0 => .app (.fn 1) (.block (.op (.foreign 7)))
    | 1 => .app (.var 0) (.num (-5))
    | _ => .num 0

/-- **The dependency calls C all the same**, by the value that the root's block gave it, with no
grant. -/
example : (eval handed.body (fun _ _ => 5) 9 [.num 0] (handed.body 0)).did = [.foreign 7] ∧
    (handed.body 1).holdsBlock = false ∧ (handed.body 1).foreign = [] ∧
    (handed.body 0).foreign = [7] := by decide

example : Granted handed fun _ => False := by
  intro g h
  match g with
  | 0 => exact .inl rfl
  | 1 => cases h
  | g + 2 => cases h

/-- A name outside a block is refused, called or not, and one in a closure in a block isn't. -/
example : (Tm.app (.op (.foreign 7)) (.num 1)).outside false = [.foreign 7] ∧
    (Tm.op .read).outside false = [.read] ∧
    (Tm.block (.lam (.app (.op .toStr) (.var 0)))).outside false = [] ∧
    (Tm.lam (.app (.block (.num 0)) (.op .write))).outside false = [.write] := by decide

/-- `foreign` gives each name once, where it is first named. -/
example : (Tm.block (.app (.op (.foreign 3)) (.app (.op (.foreign 1)) (.op (.foreign 3))))).foreign
    = [3, 1] := by decide

end Unsafe

end Builds

end Stilt
