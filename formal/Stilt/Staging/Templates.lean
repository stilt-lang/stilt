import Stilt.Staging.SmallGrammar

/-!
# Templates

A pattern binds each of its fragments to a form, or to one binding for each round of the
repetition that holds it. `fillTempls` writes a template with those bindings, and fails where a
template asks for what isn't there: a fragment that isn't bound, one bound to rounds where one
form is wanted, a repetition whose fragments ran different numbers of rounds or that names
none. The rules of macros.templates (`checkTemplate`) are what makes it never fail: `Stilt.Staging.Filled`
proves it, and the examples of `Stilt.Staging.Uses` break each rule.
-/

namespace Stilt.Staging

/-- A template (macros.templates): tokens, groups, fragments by name, and repetitions. -/
inductive Templ where
  | tok (t : Tok)
  | group (d : Delim) (ts : List Templ)
  | frag (name : String)
  | rep (ts : List Templ) (sep : Option Tok)
  deriving Repr

/-- What an expansion holds: the tokens a template writes, and forms that a use gave its
fragments, each standing as one form whatever is around it (macros.expansion). -/
inductive Piece where
  | tok (t : Tok)
  | group (d : Delim) (ps : List Piece)
  | form (kind : Kind) (trees : List Tree)
  deriving Repr

/-- What a fragment is bound to: a form, or a binding for each round. -/
inductive Bound where
  | form (kind : Kind) (trees : List Tree)
  | rounds (bs : List Bound)
  deriving Repr

/-- The bindings of a pattern. -/
abbrev Bindings := String → Option Bound

mutual

/-- The fragments a template names, in order. -/
def Templ.names : Templ → List String
  | .tok _ => []
  | .group _ ts | .rep ts _ => templNames ts
  | .frag x => [x]

/-- The fragments templates name, in order. -/
def templNames : List Templ → List String
  | [] => []
  | t :: ts => t.names ++ templNames ts

end

/-! ## Writing a template -/

/-- The rounds a fragment is bound to. -/
def Bindings.rounds (ρ : Bindings) (x : String) : Option (List Bound) :=
  match ρ x with
  | some (.rounds bs) => some bs
  | _ => none

/-- How many rounds a repetition runs: as many as every fragment it names was bound in. None
when they differ, when one isn't bound to rounds, or when it names no fragment. -/
def Bindings.count (ρ : Bindings) : List String → Option Nat
  | [] => none
  | [x] => (ρ.rounds x).map (·.length)
  | x :: xs =>
    match ρ.rounds x, ρ.count xs with
    | some bs, some n => if bs.length = n then some n else none
    | _, _ => none

/-- The bindings of a round, for the fragments that the repetition names. -/
def Bindings.round (ρ : Bindings) (xs : List String) (i : Nat) : Bindings := fun x =>
  if x ∈ xs then (ρ.rounds x).bind (·[i]?) else none

/-- The tokens that a separator writes. -/
def sepPieces : Option Tok → List Piece
  | some t => [.tok t]
  | none => []

/-- Rounds, with the separator between two. -/
def joined (sep : Option Tok) : List (List Piece) → List Piece
  | [] => []
  | [r] => r
  | r :: rs => r ++ sepPieces sep ++ joined sep rs

/-- The results of all, when each has one. -/
def allSome {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: rest => (allSome rest).map (a :: ·)

mutual

/-- A template with its fragments replaced by what they are bound to, or nothing when it asks
for a binding that isn't there (macros.templates, macros.expansion). -/
def Templ.fill (ρ : Bindings) : Templ → Option (List Piece)
  | .tok t => some [.tok t]
  | .group d ts => (fillTempls ρ ts).map fun ps => [.group d ps]
  | .frag x => match ρ x with
    | some (.form k ts) => some [.form k ts]
    | _ => none
  | .rep ts sep =>
    match ρ.count (templNames ts) with
    | none => none
    | some n =>
      (allSome ((List.range n).map fun i => fillTempls (ρ.round (templNames ts) i) ts)).map (joined sep)

/-- Templates one after another, filled. -/
def fillTempls (ρ : Bindings) : List Templ → Option (List Piece)
  | [] => some []
  | t :: ts => match t.fill ρ, fillTempls ρ ts with
    | some ps, some qs => some (ps ++ qs)
    | _, _ => none

end

/-! ## What a pattern binds -/

mutual

/-- What a match binds the fragments of a matcher to. A repetition binds each of its fragments
to its binding in each round. -/
def Matcher.bind : Matcher → Found → Bindings
  | .group _ ms, .group fs => bindAll ms fs
  | .frag x k, .frag _ _ ts => fun y => if y = x then some (.form k ts) else none
  | .rep ms _ _, .rep rs => fun y =>
    if y ∈ namesAll ms then some (.rounds (rs.filterMap fun r => bindAll ms r y)) else none
  | _, _ => fun _ => none

def bindAll : List Matcher → List Found → Bindings
  | m :: ms, f :: fs => fun y => (m.bind f y).or (bindAll ms fs y)
  | _, _ => fun _ => none

end

/-- The repetitions that a fragment is bound in, outermost first, each known by the fragments it
holds: a pattern names a fragment once and a repetition holds one at least
(macros.pattern-checks), so two repetitions side by side hold different ones. -/
abbrev Path := List (List String)

mutual

/-- Where a matcher binds each of its fragments. -/
def Matcher.paths : Matcher → String → Option Path
  | .tok _ => fun _ => none
  | .group _ ms => pathsAll ms
  | .frag x _ => fun y => if y = x then some [] else none
  | .rep ms _ _ => fun y => (pathsAll ms y).map (namesAll ms :: ·)

/-- Where matchers bind each of their fragments. -/
def pathsAll : List Matcher → String → Option Path
  | [] => fun _ => none
  | m :: ms => fun y => (m.paths y).or (pathsAll ms y)

end

/-- What a repetition binds, seen from inside it. -/
def within (b : String → Option Path) (id : List String) : String → Option Path := fun x =>
  match b x with
  | some (id' :: p) => if id' = id then some p else none
  | _ => none

mutual

/-- The rules of macros.templates, `b` giving where each fragment is bound, seen from where the
template stands. A fragment is named inside exactly the repetitions it was bound in, and a
repetition names one fragment at least. The repetition of the pattern that a repetition
follows is the one that binds the first fragment it names, so every other comes from it too. -/
def Templ.check (b : String → Option Path) : Templ → Bool
  | .tok _ => true
  | .group _ ts => checkTemplates b ts
  | .frag x => b x == some []
  | .rep ts _ => match templNames ts with
    | [] => false
    | x :: _ => match b x with
      | some (id :: _) => checkTemplates (within b id) ts
      | _ => false

def checkTemplates (b : String → Option Path) : List Templ → Bool
  | [] => true
  | t :: ts => t.check b && checkTemplates b ts

end

/-- The rules of macros.templates on an arm's template. -/
def checkTemplate (ms : List Matcher) (ts : List Templ) : Bool := checkTemplates (pathsAll ms) ts

/-- The rule of macros.pattern-checks that a pattern gives each fragment's name once. -/
def distinct (ms : List Matcher) : Bool := decide (namesAll ms).Nodup

end Stilt.Staging
