import Stilt.Recovery.Kept

/-!
# Sessions of the REPL

A session holds its module and its bindings, and an input changes them as chapter 19 says. What an
input does (`Effect`) isn't computed here: `Session.after` defines what each such effect leaves of
the session, so that an input that is refused, has an error, raises or panics changes no binding is
part of the definition. Proved of it is that an input that binds names changes those names alone,
and that `:module` keeps every binding. `Session.typed_after` puts
this together with `Stilt.Recovery.Kept`: each binding of a session has its type in the program
as it is, after any inputs and any edits.
-/

namespace Stilt.Recovery

/-- A binding: a name, the type that its `let` gave it and its value. -/
structure Bound where
  name : Name
  type : Ty
  value : Value

/-- A session: its module and its bindings, the latest first. -/
structure Session where
  module : Name
  bindings : List Bound

/-! ## Scope -/

/-- What a name of an input can stand for. -/
inductive Meaning where
  | binding (b : Bound)
  | item (module name : Name)
  | imported (name : Name)
  | prelude (name : Name)

/-- The names that a program's modules give. -/
structure Modules where
  exists_ : Name → Bool
  items : Name → List Name
  /-- The modules that a module imports with `use`. -/
  uses : Name → List Name
  prelude : List Name

/-- The binding that a name has: the latest. -/
def Session.bound? (s : Session) (x : Name) : Option Bound := s.bindings.find? (·.name == x)

/-- **What a name of an input stands for** (repl.scope): a binding of the session, then an item of
its module, then a module that it imports, then an item of the prelude.

 -/
def Session.meaning (M : Modules) (s : Session) (x : Name) : Option Meaning :=
  match s.bound? x with
  | some b => some (.binding b)
  | none =>
    if x ∈ M.items s.module then some (.item s.module x)
    else if x ∈ M.uses s.module then some (.imported x)
    else if x ∈ M.prelude then some (.prelude x)
    else none

/-- `:module NAME`, which makes a module of the program or of the standard library the session's,
and is refused for any other name. -/
def Session.enter (M : Modules) (s : Session) (m : Name) : Session × Bool :=
  if M.exists_ m then ({ s with module := m }, true) else (s, false)

/-- A binding hides an item of its name, in every module. -/
theorem Session.binding_hides {M : Modules} {s : Session} {x : Name} {b : Bound}
    (h : s.bound? x = some b) (m : Name) :
    ({ s with module := m } : Session).meaning M x = some (.binding b) := by
  simp only [meaning]
  rw [show ({ s with module := m } : Session).bound? x = some b from h]

/-- **`:module` keeps the bindings** (repl.scope), and a name that is no module changes
nothing. -/
theorem Session.enter_keeps (M : Modules) (s : Session) (m : Name) :
    (s.enter M m).1.bindings = s.bindings ∧ (M.exists_ m = false → (s.enter M m).1 = s) := by
  unfold enter
  split
  · rename_i h; exact ⟨rfl, fun h' => by rw [h] at h'; cases h'⟩
  · exact ⟨rfl, fun _ => rfl⟩

/-- After `:module m`, an input sees the items of `m`, its private ones too, where no binding hides
them. -/
theorem Session.enter_sees {M : Modules} {s : Session} {m x : Name} (hm : M.exists_ m = true)
    (hx : x ∈ M.items m) (hb : s.bound? x = none) :
    (s.enter M m).1.meaning M x = some (.item m x) := by
  simp only [enter, hm, ite_true, meaning]
  rw [show ({ s with module := m } : Session).bound? x = none from hb]
  simp [hx]

/-! ## Inputs -/

/-- What an input other than a command does. -/
inductive Effect where
  /-- It isn't one statement that is an expression or a `let`, or it has an error, or meets the
  error type: it isn't run. -/
  | refused
  /-- An expression, with its value and its type. -/
  | answers (v : Value) (τ : Ty)
  /-- A `let`, with the names that its pattern binds, in order. -/
  | binds (bs : List Bound)
  | raises
  | panics
  /-- `exit`, a stack overflow or running out of memory, with the status. -/
  | ends (status : Nat)

/-- The session after an input, and the status that it ends with, if it ends
(repl.input-checking, repl.answers, repl.running-inputs). A `let` binds its names, and a name bound
again replaces its binding.

Missing from repl.answers: the text of an answer. -/
def Session.after (s : Session) : Effect → Session × Option Nat
  | .binds bs => ({ s with bindings := bs.reverse ++
      (s.bindings.filter fun b => !(bs.map Bound.name).contains b.name) }, none)
  | .ends n => (s, some n)
  | _ => (s, none)

/-- **An input that is refused, has an error, raises or panics changes no binding**
(repl.input-checking, repl.running-inputs), and neither does an expression. -/
theorem Session.after_changes {s : Session} {e : Effect} (h : ∀ bs, e ≠ .binds bs) :
    (s.after e).1 = s := by
  cases e with
  | binds bs => exact absurd rfl (h bs)
  | _ => rfl

theorem find_filter {bs : List Bound} {names : List Name} {x : Name} (h : x ∉ names) :
    (bs.filter fun b => !names.contains b.name).find? (·.name == x) = bs.find? (·.name == x) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases hb : b.name = x
    · have : (!names.contains b.name) = true := by simpa [hb] using h
      rw [List.filter_cons_of_pos (by exact this), List.find?_cons_of_pos (by simpa using hb),
        List.find?_cons_of_pos (by simpa using hb)]
    · rw [List.find?_cons_of_neg (by simpa using hb), ← ih]
      by_cases hn : (!names.contains b.name) = true
      · rw [List.filter_cons_of_pos (by exact hn), List.find?_cons_of_neg (by simpa using hb)]
      · rw [List.filter_cons_of_neg (by exact hn)]

/-- A name bound again has one binding, the new one, so a drop of it brings no other back. -/
theorem Session.after_replaces (s : Session) (bs : List Bound) {b : Bound}
    (h : b ∈ (s.after (.binds bs)).1.bindings) (hn : b.name ∈ bs.map Bound.name) : b ∈ bs := by
  simp only [after, List.mem_append, List.mem_reverse, List.mem_filter] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact absurd hn h

/-- **A `let` changes the names it binds and no other** (repl.answers). -/
theorem Session.after_binds (s : Session) (bs : List Bound) (x : Name) :
    (x ∉ bs.map Bound.name → (s.after (.binds bs)).1.bound? x = s.bound? x) ∧
      (∀ b ∈ bs, b.name = x → (bs.map Bound.name).Nodup →
        (s.after (.binds bs)).1.bound? x = some b) := by
  constructor
  · intro h
    simp only [after, bound?, List.find?_append]
    rw [List.find?_eq_none.2, Option.none_or, find_filter h]
    intro b hb hx
    exact h (List.mem_map.2 ⟨b, List.mem_reverse.1 hb, by simpa using hx⟩)
  · intro b hb hx hn
    simp only [after, bound?, List.find?_append]
    cases h : bs.reverse.find? (·.name == x) with
    | none => exact absurd (by simpa using hx) (List.find?_eq_none.1 h b (List.mem_reverse.2 hb))
    | some c =>
      have hc := List.mem_reverse.1 (List.mem_of_find?_eq_some h)
      have hcx : c.name = x := by simpa using List.find?_some h
      rw [Option.some_or, Option.some.injEq]
      -- Two of its names are never the same (declarations.unique-names).
      clear h
      induction bs with
      | nil => cases hb
      | cons d ds ih =>
        rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.1 hb with rfl | hb'
        · rcases List.mem_cons.1 hc with rfl | hc'
          · rfl
          · exact absurd (List.mem_map.2 ⟨c, hc', hcx.trans hx.symm⟩) hn.1
        · rcases List.mem_cons.1 hc with rfl | hc'
          · exact absurd (List.mem_map.2 ⟨b, hb', hx.trans hcx.symm⟩) hn.1
          · exact ih hb' hn.2 hc'

/-! ## Edits -/

/-- **The bindings after an edit** of the program from `D` to `D'`
(repl.bindings-across-edits). -/
def Session.Edited (D D' : Decls) (s s' : Session) : Prop :=
  s'.module = s.module ∧ s'.bindings.Sublist s.bindings ∧
    (∀ b ∈ s.bindings, b ∈ s'.bindings ↔ Kept D D' b.type)

/-- Each binding of a session has its type. -/
def Session.Typed (D : Decls) (s : Session) : Prop := ∀ b ∈ s.bindings, ValueHasType D b.value b.type

/-- What happens to a session, one step at a time: an input, or an edit of the program. -/
inductive Session.Step : Decls × Session → Decls × Session → Prop
  /-- An input whose values have their types, as those of a checked input do. -/
  | input {D s e} : (∀ bs, e = .binds bs → ∀ b ∈ bs, ValueHasType D b.value b.type) →
      Step (D, s) (D, (s.after e).1)
  | enter {D s M m} : Step (D, s) (D, (s.enter M m).1)
  | edit {D D' s s'} : s.Edited D D' s' → Step (D, s) (D', s')

/-- **Every binding of a session has its type** in the program as it is, after an input and after an
edit, whatever the edit changes (repl.bindings-across-edits). -/
theorem Session.typed_after {D D' : Decls} {s s' : Session} (h : Step (D, s) (D', s'))
    (hs : s.Typed D) : s'.Typed D' := by
  cases h with
  | input hv =>
    rename_i e
    intro b hb
    cases e with
    | binds bs =>
      simp only [after, List.mem_append, List.mem_reverse, List.mem_filter] at hb
      exact hb.elim (hv bs rfl b) fun h => hs b h.1
    | _ => exact hs b hb
  | enter =>
    intro b hb
    rename_i M m
    rw [(enter_keeps M s m).1] at hb
    exact hs b hb
  | edit he =>
    intro b hb
    have hm := he.2.1.subset hb
    obtain ⟨hu, hf⟩ := (he.2.2 b hm).1 hb
    by_cases hfn : HoldsFn D b.type
    · exact kept_functions_keep_their_type (hf hfn) (hs b hm)
    · exact kept_values_keep_their_type (hs b hm) ⟨hu, hfn⟩

/-- **An edit of bodies drops no binding**, whatever its type, and neither does a new declaration
(repl.bindings-across-edits): only what code relies on does, once it changed. -/
theorem Session.body_edit_keeps {D D' : Decls} {s s' : Session} (h : s.Edited D D' s')
    (hD : SameDeclarations D D') : ∀ b ∈ s.bindings, b ∈ s'.bindings :=
  fun b hb => (h.2.2 b hb).2 ⟨fun n _ => hD.types n, fun _ => hD⟩

/-! ## Examples -/

/-- `let x = 1`, then `let (x, y) = (2, 3)`: `x` is 2, and a failing `let x = …` leaves it. -/
example : let i (n : Int) (x : Name) : Bound := ⟨x, .int .i64, .int n⟩
    let s := ((Session.mk "main" []).after (.binds [i 1 "x"])).1
    let s := (s.after (.binds [i 2 "x", i 3 "y"])).1
    let s := (s.after .panics).1
    (s.bound? "x").map Bound.value = some (.int 2) ∧ (s.bound? "y").map Bound.value = some (.int 3) :=
  ⟨rfl, rfl⟩

end Stilt.Recovery
