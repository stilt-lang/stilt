import Stilt.Check.DeclsBasics
import Stilt.Limits
import Stilt.Alloc.Limits

/-!
# Checking limits

The limits `without panic`, `without overflow`, `without div`, `without alloc` and `without copy`
each ask for a set of functions that holds every limited one, holds no site of the fact and names
only its own (facts.inferred-facts and facts.inference). The checks below compute the greatest such
set, from which the inference of the Reference reads each fact: every function, without those that
fail while the set is what is left. A program that asks for no limit of a kind has no set to find.
-/

namespace Stilt.Check

/-- What is left of `fs` once every function that `ok` refuses, given what is left, is out: at most
`n` rounds, each of which takes one out at least. -/
private def greatest (ok : List Name → FnDecl → Bool) : Nat → List FnDecl → List Name
  | 0, fs => fs.map (·.name)
  | n + 1, fs =>
    let rest := fs.filter (ok (fs.map (·.name)))
    if rest.length = fs.length then fs.map (·.name) else greatest ok n rest

/-- The functions `fs` as a set that code under a limit may name: a trait's method is of it when
every impl's is. -/
def limitedTo (D : Decls) (overflows panics : Bool) (fs : List Name) : Limited where
  fn := fs.contains
  method t m := D.traitImpls.all fun i => i.trait != t || fs.contains (implName t i.type m)
  overflows := overflows
  panics := panics

theorem limitedTo_methods {D : Decls} {overflows panics : Bool} {fs : List Name} (t m : Name)
    (h : Head) (i : TraitImpl) (hm : (limitedTo D overflows panics fs).method t m = true)
    (hi : D.traitImpl? t h = some i) :
    (limitedTo D overflows panics fs).fn (implName t h m) = true := by
  have hmem := List.mem_of_find?_eq_some hi
  have hp := List.find?_some hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have := List.all_eq_true.1 hm i hmem
  simpa [limitedTo, hp.1, hp.2] using this

/-- Whether a program limits something, a function or `main`. -/
private def limits (p : Program) (limited : Limits → Bool) : Bool :=
  limited p.limits || p.decls.fns.any (limited ·.limits)

/-- The greatest set that a limit of `p` may count on, none when nothing has the limit. -/
private def covered (p : Program) (limited : Limits → Bool) (ok : List Name → FnDecl → Bool) :
    List Name :=
  if limits p limited then greatest ok p.decls.fns.length p.decls.fns else []

/-- The first limited function that a set doesn't hold, for a reason. -/
private def missing (p : Program) (limited : Limits → Bool) (fs : List Name) (limit : String) :
    Reason :=
  match p.decls.fns.find? fun d => limited d.limits && !fs.contains d.name with
  | some d => s!"{d.name} is `{limit}`, and the model finds the fact in it"
  | none => s!"main is `{limit}`, and the model finds the fact in it"

/-! ## `panic` and `overflow` -/

/-- Checks a limit against `panic`, `overflow` or both (`Program.PanicKeptBy`). -/
def panicKept (p : Program) (limited : Limits → Bool) (overflows panics : Bool) (limit : String) :
    Checked (p.PanicKeptBy limited overflows panics) :=
  let set := limitedTo p.decls overflows panics
  let fs := covered p limited fun fs d => d.body.panicFree (set fs)
  if h : (∀ d ∈ p.decls.fns, (set fs).fn d.name = true → d.body.panicFree (set fs) = true) ∧
      (∀ d ∈ p.decls.fns, limited d.limits = true → (set fs).fn d.name = true) ∧
      (limited p.limits = true → p.main.panicFree (set fs) = true) then
    .ok ⟨set fs, rfl, rfl, ⟨h.1, limitedTo_methods⟩, h.2.1, h.2.2⟩
  else .error (missing p limited fs limit)

/-! ## `alloc` and `copy` -/

/-- The parameters of functions limited by `without alloc`, by their functions' names and their
positions. -/
private def allocParams (D : Decls) : List (FnDecl × List (Nat × Param)) :=
  (D.fns.filter (·.limits.alloc)).map fun d =>
    (d.markMoves, (List.range d.params.length).zip d.params)

/-- The least set of in-place parameters (facts.in-place-parameters): from none, each parameter
whose storage may reach a write in place, given those found. -/
private def leastInPlace (D : Decls) (ps : List (FnDecl × List (Nat × Param))) :
    Nat → List (Name × Nat) → List (Name × Nat)
  | 0, found => found
  | n + 1, found =>
    let next := ps.flatMap fun (d, qs) => qs.filterMap fun (k, q) =>
      if d.body.feedsInPlace D (fun f k => found.contains (f, k)) q.name then some (d.name, k)
      else none
    if next.length = found.length then found else leastInPlace D ps n next

/-- The in-place parameters of a program's functions, as a table. -/
private def inPlaceTable (D : Decls) : List (Name × Nat) :=
  let ps := allocParams D
  leastInPlace D ps ((ps.map fun q => q.2.length).sum + 1) []

/-- A table of parameters as a set of them. -/
private def ofTable (t : List (Name × Nat)) (f : Name) (k : Nat) : Bool := t.contains (f, k)

/-- Checks a table of in-place parameters (`Decls.InPlaceParams`). -/
private def inPlaceParams (D : Decls) (t : List (Name × Nat)) :
    Checked (D.InPlaceParams (ofTable t)) :=
  if h : (∀ q ∈ t, (D.fn? q.1).any (·.limits.alloc) = true) ∧
      ∀ d ∈ D.fns, d.limits.alloc = true → ∀ k ∈ List.range d.params.length, ∀ q ∈ d.params[k]?,
        d.markMoves.body.feedsInPlace D (ofTable t) q.name = true → ofTable t d.name k = true then
    .ok ⟨fun f k hf => (Option.any_eq_true _ _).1 (h.1 (f, k) (List.contains_iff_mem.1 hf)),
      fun d hd ha k q hq => h.2 d hd ha k
        (List.mem_range.2 (List.getElem?_eq_some_iff.1 hq).1) q hq⟩
  else .error "the in-place parameters of functions limited by `without alloc` are not closed"

/-- Checks `without alloc` (`Program.AllocLimited`). -/
def allocLimited (p : Program) : Checked p.AllocLimited := do
  let D := p.decls
  let IP := inPlaceTable D
  let set := limitedTo D true false
  let fs := covered p (·.alloc) fun fs d =>
    d.body.allocFreeIn D (set fs) && d.storesOk D (ofTable IP) true
  let ⟨hIP⟩ ← inPlaceParams D IP
  if h : (∀ d ∈ D.fns, (set fs).fn d.name = true →
        d.body.allocFreeIn D (set fs) = true ∧ d.storesOk D (ofTable IP) true = true) ∧
      (∀ d ∈ D.fns, d.limits.alloc = true → (set fs).fn d.name = true) ∧
      (p.limits.alloc = true → p.main.allocFreeIn D (set fs) = true ∧
        p.main.mainStoresOk D (ofTable IP) true = true) then
    .ok ⟨set fs, ofTable IP, hIP, ⟨h.1, limitedTo_methods⟩, h.2.1, h.2.2⟩
  else .error (missing p (·.alloc) fs "without alloc")

/-- Checks `without copy` (`Program.CopyLimited`). -/
def copyLimited (p : Program) : Checked p.CopyLimited := do
  let D := p.decls
  let IP := inPlaceTable D
  let set := limitedTo D true false
  let unshared (d : FnDecl) : Bool :=
    (D.modeEnv.allShared d.params d.body).isEmpty && d.storesOk D (ofTable IP) false
  let fs := covered p (·.copy) fun fs d => d.body.namesWithin (set fs) && unshared d
  let ⟨hIP⟩ ← inPlaceParams D IP
  if h : (∀ d ∈ D.fns, (set fs).fn d.name = true →
        D.modeEnv.allShared d.params d.body = [] ∧ d.body.namesWithin (set fs) = true ∧
          d.storesOk D (ofTable IP) false = true) ∧
      (∀ d ∈ D.fns, d.limits.copy = true → (set fs).fn d.name = true) ∧
      (p.limits.copy = true → D.modeEnv.allShared [] p.main = [] ∧
        p.main.namesWithin (set fs) = true ∧ p.main.mainStoresOk D (ofTable IP) false = true) then
    .ok ⟨set fs, ofTable IP, hIP, ⟨h.1, limitedTo_methods⟩, h.2.1, h.2.2⟩
  else .error (missing p (·.copy) fs "without copy")

/-! ## `div` -/

/-- What the check knows of a function without `div`: its rank, and how its self-calls go down. -/
private abbrev Ranks := List (Name × Nat × Descent)

private def rankOf (R : Ranks) (f : Name) : Nat := ((R.lookup f).map (·.1)).getD 0
private def descentOf (R : Ranks) (f : Name) : Descent := ((R.lookup f).map (·.2)).getD (.parts 0)

/-- The positions of a function's non-escaping parameters, which its body may call through. -/
private def haltingAt (D : Decls) (f : Name) : List Nat :=
  (D.fn? f).elim [] fun d =>
    (List.range d.params.length).filter fun k => (d.params[k]?).any (·.implicit.isSome)

private theorem haltingAt_implicit {D : Decls} {f : Name} {d : FnDecl} (hd : D.fn? f = some d)
    (k : Nat) (hk : k ∈ haltingAt D f) : ∃ q, d.params[k]? = some q ∧ q.implicit.isSome = true := by
  simp only [haltingAt, hd, Option.elim_some, List.mem_filter] at hk
  exact (Option.any_eq_true _ _).1 hk.2

/-- The functions of `R`, as a set. -/
private def ranked (D : Decls) (R : Ranks) : Limited := limitedTo D true false (R.map (·.1))

/-- The way that the self-calls of `d` go down with which it adds no `div`, when it names itself,
the functions of `R` and none else: the first that passes. -/
private def descent? (D : Decls) (H : Name → List Nat) (R : Ranks) (n : Nat) (d : FnDecl) :
    Option Descent :=
  (d.descents ++ [Descent.parts 0]).find? fun k =>
    let R' := (d.name, n, k) :: R
    d.body.divFree (ranked D R') (rankOf R') H (some (d.name, k)) (d.startRoles k (H d.name))

/-- The functions that add no `div`, each ranked above those that it names: `n` rounds, each of
which adds the functions that name only those found before, and themselves. -/
private def rounds (D : Decls) (H : Name → List Nat) : Nat → Ranks → List FnDecl → Ranks
  | 0, R, _ => R
  | n + 1, R, left =>
    let found := left.filterMap fun d => (descent? D H R (R.length + 1) d).map fun k => (d.name, k)
    if found.isEmpty then R
    else rounds D H n (found.map (fun (f, k) => (f, R.length + 1, k)) ++ R)
      (left.filter fun d => !(found.map (·.1)).contains d.name)

/-- Checks `without div` (`Program.DivLimited`). -/
def divLimited (p : Program) : Checked p.DivLimited :=
  let D := p.decls
  let H := haltingAt D
  let R := if limits p (·.div) then rounds D H D.fns.length [] D.fns else []
  if h : (∀ d ∈ D.fns, (ranked D R).fn d.name = true →
        d.body.divFree (ranked D R) (rankOf R) H (some (d.name, descentOf R d.name))
          (d.startRoles (descentOf R d.name) (H d.name)) = true) ∧
      (∀ d ∈ D.fns, d.limits.div = true → (ranked D R).fn d.name = true) ∧
      (p.limits.div = true → p.main.divFree (ranked D R) (rankOf R) H none [] = true) then
    .ok ⟨ranked D R, rankOf R, descentOf R, H, fun name d hd hl => by
        obtain ⟨hmem, rfl⟩ := Decls.fn?_spec hd
        exact h.1 d hmem hl,
      fun _ _ hd k hk => haltingAt_implicit hd k hk, h.2.1, h.2.2⟩
  else .error (missing p (·.div) (R.map (·.1)) "without div")

/-! ## Every limit -/

/-- The limits that ask for a set of functions, as `Program.Accepted` states them. -/
structure LimitsKept (p : Program) : Prop where
  panic : p.PanicLimited
  overflow : p.OverflowLimited
  overflowAlone : p.OverflowAloneLimited
  div : p.DivLimited
  alloc : p.AllocLimited
  copy : p.CopyLimited

/-- Checks every limit that asks for a set of functions. -/
def limitsKept (p : Program) : Checked (LimitsKept p) := do
  let ⟨h₁⟩ ← panicKept p (·.panic) true false "without panic"
  let ⟨h₂⟩ ← panicKept p (fun l => l.panic && l.overflow) false false "without panic, overflow"
  let ⟨h₃⟩ ← panicKept p (·.overflow) false true "without overflow"
  let ⟨h₄⟩ ← divLimited p
  let ⟨h₅⟩ ← allocLimited p
  let ⟨h₆⟩ ← copyLimited p
  return ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

end Stilt.Check
