import Stilt.Names.Cycles

/-!
# Which macro a use names, and when it expands

A module names the procedural macros of another through `meta use` alone, and its pattern macros
through `use` (macros.meta-use). Both are imports, so both are among the dependencies that
`Stilt.Names.Cycles` orders, and a use expands once the modules before its own are checked
(macros.expansion-order).

* `procedural_needs_meta_use`, `pattern_needs_use`: what `b.name!` names comes from the import that
  its kind of macro asks for, and is no private macro.
* `expands_after`: in any order in which modules can be checked, the module of each procedural macro
  that a module names, and every module which that one depends on, is checked before it. So the
  macro is there to run, and it isn't one of the module's own.
* `cycle_has_no_order`: a cycle through a `meta use` has no such order, so it must be an error.
* `expansions_agree`: two orders give each use of each module the same expansion, or leave it
  failed in both.
* `broken_macro_fails`: a use of a macro whose module has an error stands as a failed use.
-/

namespace Stilt.Staging.MetaUse

open Relation (TransGen)
open Names.Cycles

variable {M Parts Code : Type}

/-- A macro that a module declares. -/
structure MacroItem where
  name : String
  procedural : Bool
  isPub : Bool

/-- A use of a macro: `b.name!(…)`, or `name!(…)` with no `b`. -/
structure Call (Parts : Type) where
  through : Option String
  name : String
  parts : Parts

/-- What checking a module gives, as far as the uses of its macros read it: how many errors it has,
and what its procedural macros give for their parts. -/
structure Checked (Parts Code : Type) where
  errors : Nat
  run : String → Parts → Code

/-- A module as macros see it. -/
structure Source (M Parts Code : Type) where
  macros : List MacroItem
  /-- The modules that `use` and `meta use` name, each with the name that it binds. -/
  uses : List (String × M)
  metaUses : List (String × M)
  calls : List (Call Parts)
  /-- What a use of one of its pattern macros is written as. -/
  pattern : String → Parts → Code
  /-- What checking gives, from the results of the modules that it imports and from what each use
  stands as: its expansion, or nothing for a failed use. -/
  check : (M → Option (Checked Parts Code)) → List (Option Code) → Checked Parts Code

/-- The macro of a name and a kind that a list of macros has and that isn't private. -/
def visible (is : List MacroItem) (procedural : Bool) (x : String) : Option MacroItem :=
  is.find? fun i => i.name == x && i.procedural == procedural && i.isPub

/-- The macro that a use names, with its module (macros.meta-use): `b.name!` is a procedural macro
that isn't private of the module that `meta use` binds to `b`, if it has one of that name, and a
pattern macro of the one that `use` binds to `b` otherwise. `name!` is a pattern macro of the
module itself. -/
def macroOf (P : M → Source M Parts Code) (m : M) (c : Call Parts) : Option (M × MacroItem) :=
  match c.through with
  | none => ((P m).macros.find? fun i => i.name == c.name && !i.procedural).map (m, ·)
  | some b =>
    (((P m).metaUses.lookup b).bind fun d => (visible (P d).macros true c.name).map (d, ·)).or
      (((P m).uses.lookup b).bind fun d => (visible (P d).macros false c.name).map (d, ·))

variable {P : M → Source M Parts Code}

theorem visible_spec {is : List MacroItem} {k : Bool} {x : String} {i : MacroItem} (h : visible is k x = some i) :
    i ∈ is ∧ i.name = x ∧ i.procedural = k ∧ i.isPub = true := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1.1, this.1.2, this.2⟩

theorem lookup_mem {b : String} {d : M} : ∀ {l : List (String × M)}, l.lookup b = some d → (b, d) ∈ l
  | (a, e) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hab
      cases h
      rw [beq_iff_eq.1 hab]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem through_spec {l : List (String × M)} {k : Bool} {b x : String} {d : M} {i : MacroItem}
    (h : ((l.lookup b).bind fun d => (visible (P d).macros k x).map (d, ·)) = some (d, i)) :
    (b, d) ∈ l ∧ i ∈ (P d).macros ∧ i.name = x ∧ i.procedural = k ∧ i.isPub = true := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨j, hj, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨lookup_mem he, visible_spec hj⟩

/-- **A procedural macro is named only through a `meta use`** (macros.meta-use): the use writes a
module's name, which a `meta use` binds, and the macro isn't private.

Missing from macros.meta-use: the errors of a use that names nothing: E0212 for a procedural macro
of the module itself, and those of a path (program.qualified-names). -/
theorem procedural_needs_meta_use {m d : M} {c : Call Parts} {i : MacroItem}
    (h : macroOf P m c = some (d, i)) (hi : i.procedural = true) :
    ∃ b, c.through = some b ∧ (b, d) ∈ (P m).metaUses ∧ i.isPub = true := by
  unfold macroOf at h
  split at h
  · obtain ⟨j, hj, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have := List.find?_some hj
    simp [hi] at this
  · rename_i b hb
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · obtain ⟨hm, -, -, -, hp⟩ := through_spec h
      exact ⟨b, hb, hm, hp⟩
    · obtain ⟨-, -, -, hk, -⟩ := through_spec h
      rw [hi] at hk; cases hk

/-- **A `meta use` makes nothing but procedural macros available** (macros.meta-use): a pattern macro
that a use names is the module's own, or one that isn't private of a module that `use` names. -/
theorem pattern_needs_use {m d : M} {c : Call Parts} {i : MacroItem}
    (h : macroOf P m c = some (d, i)) (hi : i.procedural = false) :
    (c.through = none ∧ d = m) ∨ ∃ b, c.through = some b ∧ (b, d) ∈ (P m).uses ∧ i.isPub = true := by
  unfold macroOf at h
  split at h
  · rename_i hc
    obtain ⟨j, hj, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact .inl ⟨hc, rfl⟩
  · rename_i b hb
    refine .inr ?_
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · obtain ⟨-, -, -, hk, -⟩ := through_spec h
      rw [hi] at hk; cases hk
    · obtain ⟨hm, -, -, -, hp⟩ := through_spec h
      exact ⟨b, hb, hm, hp⟩

/-! ## When a use expands -/

/-- What a module depends on: what it names with `use` and with `meta use` (program.no-cycles). -/
def Dep (P : M → Source M Parts Code) (m d : M) : Prop :=
  ∃ b, (b, d) ∈ (P m).uses ∨ (b, d) ∈ (P m).metaUses

/-- What a use stands as, from the results of the modules checked so far (macros.expansion-order): a
use of a pattern macro as its expansion, and one of a procedural macro as what the macro gives,
unless its module has an error. Nothing is a failed use. -/
def stand (P : M → Source M Parts Code) (results : M → Option (Checked Parts Code)) (m : M)
    (c : Call Parts) : Option Code :=
  match macroOf P m c with
  | none => none
  | some (d, i) =>
    if i.procedural then (results d).bind fun r => if r.errors = 0 then some (r.run c.name c.parts) else none
    else some ((P d).pattern c.name c.parts)

/-- The check of a module: its uses expand, and what they stand as is checked with it. -/
def checkModule (P : M → Source M Parts Code) (m : M) (results : M → Option (Checked Parts Code)) :
    Checked Parts Code :=
  (P m).check results ((P m).calls.map (stand P results m))

/-- **The macros that a module names are checked before it** (macros.expansion-order): when the
modules `l` are checked, in an order that dependencies allow, and `m` comes next, the module of each
procedural macro that `m` names is among them, with every module that it depends on. So it isn't
`m` itself. -/
theorem expands_after {m d : M} {l : List M} {c : Call Parts} {i : MacroItem}
    (h : Ordered (Dep P) (m :: l)) (hc : macroOf P m c = some (d, i)) (hi : i.procedural = true) :
    d ≠ m ∧ d ∈ l ∧ ∀ e, TransGen (Dep P) d e → e ∈ l := by
  obtain ⟨b, -, hm, -⟩ := procedural_needs_meta_use hc hi
  cases h with
  | cons hl hn hd =>
    have hin := hd d ⟨b, .inr hm⟩
    exact ⟨fun h => hn (h ▸ hin), hin, fun e he => hl.reaches hin he⟩

/-- **A cycle through a `meta use` is an error** (macros.meta-use, program.no-cycles): no order
checks a module that names with `meta use` one that depends on it, since the macro would run before
the module that it is in is checked. -/
theorem cycle_has_no_order [DecidableEq M] {m d : M} {b : String} (h : (b, d) ∈ (P m).metaUses)
    (hd : d = m ∨ TransGen (Dep P) d m) : ¬∃ l, Ordered (Dep P) l ∧ m ∈ l := by
  rintro ⟨l, hl, hm⟩
  have hc : TransGen (Dep P) m m := by
    rcases hd with rfl | hd
    · exact .single ⟨b, .inr h⟩
    · exact (TransGen.single ⟨b, .inr h⟩).trans hd
  exact (order_exists_iff hl.closed).1 ⟨l, hl, fun _ => Iff.rfl⟩ m hm hc

/-- What a use stands as reads the modules that its own depends on, and no other. -/
theorem stand_reads {m : M} {e e' : M → Option (Checked Parts Code)} (h : ∀ d, Dep P m d → e d = e' d)
    (c : Call Parts) : stand P e m c = stand P e' m c := by
  unfold stand
  cases hc : macroOf P m c with
  | none => rfl
  | some p =>
    obtain ⟨d, i⟩ := p
    dsimp only
    split
    · rename_i hi
      obtain ⟨b, -, hm, -⟩ := procedural_needs_meta_use hc hi
      rw [h d ⟨b, .inr hm⟩]
    · rfl

/-- The rest of a module's check reads the modules that it depends on, and no other. -/
def ReadsImports (P : M → Source M Parts Code) : Prop :=
  ∀ m e e' us, (∀ d, Dep P m d → e d = e' d) → (P m).check e us = (P m).check e' us

theorem checkModule_reads (h : ReadsImports P) : ReadsOnly (Dep P) (checkModule P) := by
  intro m e e' he
  unfold checkModule
  rw [h m e e' _ he, List.map_congr_left fun c _ => stand_reads he c]

variable [DecidableEq M]

/-- **The order in which modules are checked shows in no expansion** (macros.expansion-order,
macros.running): in two orders that dependencies allow, each use of a module stands as the same code,
or as a failed use in both. -/
theorem expansions_agree (hP : ReadsImports P) {l l' : List M} (h : Ordered (Dep P) l) (h' : Ordered (Dep P) l')
    {m : M} (hm : m ∈ l) (hm' : m ∈ l') (c : Call Parts) :
    stand P (run (checkModule P) l) m c = stand P (run (checkModule P) l') m c :=
  stand_reads (fun d hd => orders_agree (checkModule_reads hP) h h' d (h.closed m hm d hd) (h'.closed m hm' d hd)) c

/-- **A macro whose module has an error expands no use** (macros.expansion-order): in every order,
each use of it stands as a failed use (macros.failed-uses). And a macro whose module has none always
expands: its result is there.

Missing from macros.expansion-order: that such a use is no error of its own. -/
theorem broken_macro_fails {l : List M} (h : Ordered (Dep P) l) {m d : M} (hm : m ∈ l) {c : Call Parts}
    {i : MacroItem} (hc : macroOf P m c = some (d, i)) (hi : i.procedural = true) :
    ∃ r, run (checkModule P) l d = some r ∧
      stand P (run (checkModule P) l) m c = if r.errors = 0 then some (r.run c.name c.parts) else none := by
  obtain ⟨b, -, hb, -⟩ := procedural_needs_meta_use hc hi
  have hd : d ∈ l := h.closed m hm d ⟨b, .inr hb⟩
  have : ∃ r, run (checkModule P) l d = some r := by
    clear h hm
    induction l with
    | nil => cases hd
    | cons a l ih =>
      by_cases hda : d = a
      · exact ⟨_, by simp only [run, hda, ite_true]; rfl⟩
      · obtain ⟨r, hr⟩ := ih ((List.mem_cons.1 hd).resolve_left hda)
        exact ⟨r, by simpa only [run, hda, ite_false] using hr⟩
  obtain ⟨r, hr⟩ := this
  exact ⟨r, hr, by simp [stand, hc, hi, hr]⟩

/-! ## Examples -/

/-- `sql` declares the procedural macro `query` and a private one, `text.sql` a pattern macro of each
name, and `main` names both modules `sql`. -/
def example3 : String → Source String Unit String := fun m =>
  let none' := fun _ _ => (⟨0, fun x _ => x⟩ : Checked Unit String)
  if m = "main" then ⟨[⟨"local", false, false⟩, ⟨"own", true, true⟩], [("sql", "text.sql")], [("sql", "sql")], [], fun x _ => x, none'⟩
  else if m = "sql" then ⟨[⟨"query", true, true⟩, ⟨"escape", true, false⟩], [], [], [], fun x _ => x, none'⟩
  else if m = "text.sql" then
    ⟨[⟨"query", false, true⟩, ⟨"escape", false, true⟩, ⟨"quote", false, true⟩], [], [], [], fun x _ => x, none'⟩
  else ⟨[], [], [], [], fun x _ => x, none'⟩

/-- The module that a use in `main` names a macro of. -/
def homeOf (b : Option String) (x : String) : Option (String × Bool) :=
  (macroOf example3 "main" ⟨b, x, ()⟩).map fun p => (p.1, p.2.procedural)

/-- `sql.query!` is the procedural macro, `sql.escape!`, whose procedural macro is private, and
`sql.quote!` the pattern macros, and a module names its own pattern macros and none of its own
procedural ones. -/
example : homeOf (some "sql") "query" = some ("sql", true) ∧ homeOf (some "sql") "escape" = some ("text.sql", false) ∧
    homeOf (some "sql") "quote" = some ("text.sql", false) ∧ homeOf none "local" = some ("main", false) ∧
    homeOf none "own" = none := by decide

end Stilt.Staging.MetaUse
