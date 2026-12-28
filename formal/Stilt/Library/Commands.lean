import Stilt.Library.Maps.Functions

/-!
# The commands of `std.process`

A `Command` and the functions that build it (std.process-commands), and what `begin` hands to
the native that starts the program: the variables to set and those to remove, once for each
name. `begin_environment` says that the program then runs with the environment that the
changes give one after another, so the last change of each name counts. Starting the program,
its status and what it writes are the operating system's.
-/

namespace Stilt.Library.Commands

/-- A `str`. -/
abbrev Str := List Char

/-- `Command`. -/
structure Command where
  program : Str
  args : List Str
  env : List (Str × Option Str)
  dir : Str
  input : Str
  deriving DecidableEq, Repr

namespace Command

/-- `Command.new(program)`. -/
def new (program : Str) : Command := ⟨program, [], [], [], []⟩

def withArg (c : Command) (arg : Str) : Command := { c with args := c.args ++ [arg] }

def withArgs (c : Command) (args : List Str) : Command := { c with args := c.args ++ args }

def withEnv (c : Command) (name value : Str) : Command :=
  { c with env := c.env ++ [(name, some value)] }

def withoutEnv (c : Command) (name : Str) : Command := { c with env := c.env ++ [(name, none)] }

def withDir (c : Command) (dir : Str) : Command := { c with dir }

def withInput (c : Command) (input : Str) : Command := { c with input }

end Command

/-- `changes(env)`: the names and values to set, in pairs, and the names to remove. -/
def changes (env : List (Str × Option Str)) : List Str × List Str := Id.run do
  let mut last : Map Str (Option Str) := Maps.new
  for (name, value) in env do
    last := Maps.insert last name value
  let mut set : List Str := []
  let mut removed : List Str := []
  for (name, value) in Maps.entries last do
    match value with
    | some v =>
      set := Lists.push set name
      set := Lists.push set v
    | none => removed := Lists.push removed name
  return (set, removed)

/-- The variables of a program: the value of each name, or `None`. -/
abbrev Environment := Str → Option Str

/-- One change to an environment. -/
def change (e : Environment) (name : Str) (value : Option Str) : Environment :=
  fun n => if n = name then value else e n

/-- An environment with the variables of `set`, names and values in pairs, set. -/
def setAll (e : Environment) : List Str → Environment
  | name :: value :: rest => setAll (change e name (some value)) rest
  | _ => e

/-- An environment with the variables of `removed` removed. -/
def removeAll (e : Environment) (removed : List Str) : Environment :=
  removed.foldl (fun e name => change e name none) e

/-- What an entry adds to the variables to set. -/
def toSet (c : Str × Option Str) : List Str := match c.2 with
  | some v => [c.1, v]
  | none => []

/-- What an entry adds to the variables to remove. -/
def toRemove (c : Str × Option Str) : List Str := match c.2 with
  | some _ => []
  | none => [c.1]

theorem changes_eq (env : List (Str × Option Str)) :
    changes env = ((Maps.fromEntries env).entries.flatMap toSet,
      (Maps.fromEntries env).entries.flatMap toRemove) := by
  have loop : ∀ (es : List (Str × Option Str)) (s : List Str × List Str)
      (body : Str × Option Str → List Str × List Str → Id (ForInStep (List Str × List Str))),
      (∀ c s, body c s = .yield (s.1 ++ toSet c, s.2 ++ toRemove c)) →
      Id.run (forIn es s body) = (s.1 ++ es.flatMap toSet, s.2 ++ es.flatMap toRemove) := by
    intro es s body hb
    induction es generalizing s with
    | nil => simp
    | cons c es ih =>
      rw [List.forIn_cons, hb]
      show Id.run (forIn es (s.1 ++ toSet c, s.2 ++ toRemove c) body) = _
      rw [ih]; simp
  have hc := loop (Maps.entries (Maps.fromEntries env)) ([], []) (fun c s => match c.2 with
    | some v => .yield (Lists.push (Lists.push s.1 c.1) v, s.2)
    | none => .yield (s.1, Lists.push s.2 c.1)) (by
      rintro ⟨n, _ | v⟩ s <;> simp [toSet, toRemove, Lists.push])
  rw [Maps.entries_eq, List.nil_append, List.nil_append] at hc
  rw [← hc, ← Maps.entries_eq]
  rfl

theorem setAll_eq {es : List (Str × Option Str)} (h : es.Pairwise fun a b => (a.1 == b.1) = false)
    (e : Environment) (n : Str) :
    setAll e (es.flatMap toSet) n = match Maps.find es n with
      | some (some v) => some v
      | _ => e n := by
  induction es generalizing e with
  | nil => rfl
  | cons c es ih =>
    obtain ⟨k, o⟩ := c
    obtain ⟨hk, h'⟩ := List.pairwise_cons.1 h
    by_cases hn : n = k
    · subst hn
      have hf := Maps.find_eq_none.2 hk
      cases o with
      | none => simp [toSet, ih h', hf, Maps.find]
      | some v => simp [toSet, setAll, ih h', hf, Maps.find, change]
    · cases o with
      | none => simp [toSet, ih h', Maps.find, hn]
      | some v => simp [toSet, setAll, ih h', Maps.find, change, hn]

theorem removeAll_eq {es : List (Str × Option Str)}
    (h : es.Pairwise fun a b => (a.1 == b.1) = false) (e : Environment) (n : Str) :
    removeAll e (es.flatMap toRemove) n = match Maps.find es n with
      | some none => none
      | _ => e n := by
  induction es generalizing e with
  | nil => rfl
  | cons c es ih =>
    obtain ⟨k, o⟩ := c
    obtain ⟨hk, h'⟩ := List.pairwise_cons.1 h
    have ih := ih h'
    simp only [removeAll] at ih
    by_cases hn : n = k
    · subst hn
      have hf := Maps.find_eq_none.2 hk
      cases o with
      | none => simp [removeAll, toRemove, ih, hf, Maps.find, change]
      | some v => simp [removeAll, toRemove, ih, hf, Maps.find]
    · cases o with
      | none => simp [removeAll, toRemove, ih, Maps.find, change, hn]
      | some v => simp [removeAll, toRemove, ih, Maps.find, hn]

theorem foldl_change (env : List (Str × Option Str)) (e : Environment) (n : Str) :
    env.foldl (fun e c => change e c.1 c.2) e n = (Maps.find env.reverse n).getD (e n) := by
  induction env generalizing e with
  | nil => rfl
  | cons c env ih =>
    obtain ⟨k, o⟩ := c
    rw [List.foldl_cons, ih, List.reverse_cons, Maps.find_append]
    cases Maps.find env.reverse n with
    | some v => rfl
    | none => by_cases hn : n = k <;> simp [change, Maps.find, hn]

/-- The environment that `begin` asks for is the one that the changes give one after another:
the last change of each name counts, whatever the order and the names of the others
(std.process).

Missing from std.process: running a program, its input, its output and its status. -/
theorem begin_environment (e : Environment) (env : List (Str × Option Str)) :
    removeAll (setAll e (changes env).1) (changes env).2 =
      env.foldl (fun e c => change e c.1 c.2) e := by
  funext n
  have hd : Maps.Distinct (Maps.fromEntries env) := by
    rw [Maps.fromEntries_eq]; exact Maps.distinct_insertAll Maps.distinct_new env
  have hf : Maps.find (Maps.fromEntries env).entries n = Maps.find env.reverse n := by
    have := Maps.get_insertAll (Maps.new : Map Str (Option Str)) env n
    rw [← Maps.fromEntries_eq] at this
    simpa [Maps.get, Maps.new, Maps.find] using this
  rw [changes_eq, removeAll_eq hd, setAll_eq hd, hf, foldl_change]
  cases Maps.find env.reverse n with
  | none => rfl
  | some o => cases o <;> rfl

/-- Each function that builds a command changes its own field and keeps the others, and what
`with_arg`, `with_args`, `with_env` and `without_env` add comes after what the command has
(std.process-commands).

Missing from std.process-commands: `process.run`. -/
theorem build_spec (c : Command) (arg name value dir input : Str) (args : List Str) :
    (c.withArg arg = c.withArgs [arg]) ∧
      ((c.withArgs args).args = c.args ++ args ∧ (c.withArgs args).env = c.env ∧
        (c.withArgs args).program = c.program) ∧
      ((c.withEnv name value).env = c.env ++ [(name, some value)] ∧
        (c.withEnv name value).args = c.args) ∧
      ((c.withoutEnv name).env = c.env ++ [(name, none)] ∧ (c.withoutEnv name).args = c.args) ∧
      ((c.withDir dir).dir = dir ∧ (c.withDir dir).input = c.input) ∧
      ((c.withInput input).input = input ∧ (c.withInput input).dir = c.dir) :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Setting `A`, removing it and setting `B` leaves a program with `B` alone changed, and one
name set twice has its last value. -/
example :
    changes [("A".toList, some "1".toList), ("A".toList, none), ("B".toList, some "2".toList)] =
      (["B".toList, "2".toList], ["A".toList]) ∧
    changes [("A".toList, some "1".toList), ("A".toList, some "2".toList)] =
      (["A".toList, "2".toList], []) := by decide

end Stilt.Library.Commands
