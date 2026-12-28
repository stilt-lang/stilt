import ProofMap.Theorem
import ProofMap.Reference

/-!
# How much the model says of a paragraph

A paragraph that a doc comment of the model cites has one of four statuses, the first that
holds:

- **stated**: a theorem that `soundness` rests on cites it, or one of its promises does;
- **used**: a definition that `soundness` rests on cites it, or a check that its proof uses;
- **checked**: only a check that the proof never uses cites it, or what such a check alone
  is made of, so nothing is promised of it;
- **apart**: only declarations that `soundness` doesn't reach cite it.

One that no doc comment cites is **described** when a module's doc names it, and **none**
otherwise. The graph decides all six. What a citation means is its author's word, and what it
leaves out is a gap: a `Missing from` block of the same doc comment, or an entry of `gaps.txt`
for a doc comment that doesn't say it yet.
-/

open Lean

namespace ProofMap

/-- What `soundness` rests on, by index: what its proof needs, and all that its statement
reaches, the checks that the proof doesn't use included. -/
structure Behind where
  needed : Std.HashSet Nat
  all : Std.HashSet Nat

/-- The declarations reached from `soundness`, where `next` gives what each one uses. -/
def closure (decls : Array Decl) (index : Std.HashMap Name Nat) (next : Decl → Array Name) :
    Std.HashSet Nat := Id.run do
  let some start := index[`Stilt.soundness]? | return {}
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[start]
  while h : todo.size > 0 do
    let i := todo.back
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    for n in next decls[i]! do
      if let some j := index[n]? then todo := todo.push j
  return seen

/-- What `soundness` rests on, given its checks. -/
def behind (decls : Array Decl) (index : Std.HashMap Name Nat) (checks : Array Field) : Behind :=
  let whole (d : Decl) := d.statement ++ d.body
  let taken := (checks.filter (·.used)).flatMap (·.uses)
  { all := closure decls index whole
    needed := closure decls index fun d =>
      if d.name == `Stilt.Program.Accepted then taken else whole d }

/-- The citations in a doc comment, without the gaps that it names. -/
def cites (ids prefixes : Std.HashSet String) (doc : String) : Array String × Array String :=
  citations ids prefixes (splitGaps doc).2

/-- The paragraphs that each status holds, one that two hold being of the first. -/
structure Cited where
  stated : Std.HashSet String := {}
  used : Std.HashSet String := {}
  checked : Std.HashSet String := {}
  apart : Std.HashSet String := {}
  described : Std.HashSet String := {}

/-- The status of a paragraph. -/
def Cited.status (c : Cited) (id : String) : String :=
  if c.stated.contains id then "stated" else if c.used.contains id then "used"
  else if c.checked.contains id then "checked" else if c.apart.contains id then "apart"
  else if c.described.contains id then "described" else "none"

/-- Sorts the citations of every declaration, `each`, by what `soundness` does with it. The
fields of `Accepted` and `Promises` are sorted one by one, each by its own doc. -/
def cited (decls : Array Decl) (each : Array (Array String)) (r : Behind)
    (cite : String → Array String) (checks promises : Array Field)
    (described : Std.HashSet String) : Cited := Id.run do
  let mut c : Cited := { described }
  let add (s : Std.HashSet String) (ids : Array String) := ids.foldl (·.insert ·) s
  for h : i in [0:decls.size] do
    let d := decls[i]
    if d.name == `Stilt.Program.Accepted then
      c := { c with used := add c.used (cite (d.doc.getD "")) }
    else if !r.all.contains i then c := { c with apart := add c.apart each[i]! }
    else if !r.needed.contains i then c := { c with checked := add c.checked each[i]! }
    else if d.kind == "theorem" then c := { c with stated := add c.stated each[i]! }
    else if d.name != `Stilt.Program.Promises then c := { c with used := add c.used each[i]! }
  for f in checks do
    let ids := cite (f.doc.getD "")
    c := if f.used then { c with used := add c.used ids }
      else { c with checked := add c.checked ids }
  for f in promises do c := { c with stated := add c.stated (cite (f.doc.getD "")) }
  return c

/-! ## Gaps -/

/-- The gaps of the model, by paragraph, and what is wrong with them. -/
structure Gaps where
  of : Std.HashMap String (Array String) := {}
  problems : Array String := #[]

/-- Adds a gap that `source` names. -/
def Gaps.add (g : Gaps) (gap : Gap) : Gaps :=
  let old := g.of[gap.id]?.getD #[]
  if old.contains gap.text then g else { g with of := g.of.insert gap.id (old.push gap.text) }

def Gaps.wrong (g : Gaps) (problem : String) : Gaps :=
  { g with problems := g.problems.push problem }

/-- The gaps that the doc comments name. Each is of a paragraph that the same doc comment
cites: a gap alone would say what is missing from nothing. -/
def docGaps (decls : Array Decl) (each : Array (Array String)) (name : Name → String) :
    Gaps := Id.run do
  let mut g : Gaps := {}
  for h : i in [0:decls.size] do
    let d := decls[i]
    for doc in d.partDocs ++ d.doc.toArray do
      for b in blocks doc do
        if let some gap := gap? b then
          g := if each[i]!.contains gap.id then g.add gap else
            g.wrong s!"{name d.name} says what is missing from `{gap.id}`, which it doesn't cite"
        else if b.startsWith gapMark then
          g := g.wrong s!"{name d.name} has a gap without a paragraph and a colon: {b}"
  return g

/-- Adds the gaps of `gaps.txt`, each of a paragraph that a declaration cites and whose doc
comments name no gap, so that one written in both places is found. -/
def fileGaps (text : String) (isCited : String → Bool) (g : Gaps) : Gaps := Id.run do
  let inDocs := g.of
  let mut g := g
  for b in blocks text do
    if b == "" || b.startsWith "#" then continue
    let some gap := gap? b | g := g.wrong s!"gaps.txt has a block that names no gap: {b}"
    if !isCited gap.id then
      g := g.wrong s!"gaps.txt says what is missing from `{gap.id}`, which no declaration cites"
    else if inDocs.contains gap.id then
      g := g.wrong s!"gaps.txt says what is missing from `{gap.id}`, and so does a doc comment"
    else g := g.add gap
  return g

end ProofMap
