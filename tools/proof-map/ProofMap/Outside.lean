import ProofMap.Status

/-!
# What no theorem could state

Some paragraphs of the Reference aren't about programs: what a command prints, what another
program does, a limit, a rule for releases. `outside.txt` lists them by reason, so that the
map doesn't count them among what the model misses.
-/

open Lean

namespace ProofMap

/-- The paragraphs outside a proof, each with its reason, and what is wrong with the list. -/
structure Outside where
  of : Std.HashMap String String := {}
  problems : Array String := #[]

def Outside.wrong (o : Outside) (problem : String) : Outside :=
  { o with problems := o.problems.push s!"outside.txt {problem}" }

/-- Adds a paragraph under the reason `why`: one of the Reference, that no declaration cites
and that the list doesn't have yet. -/
def Outside.add (isParagraph isCited : String → Bool) (why : String) (o : Outside)
    (id : String) : Outside :=
  if !isParagraph id then o.wrong s!"lists `{id}`, which is no paragraph of the Reference"
  else if isCited id then o.wrong s!"lists `{id}`, which a declaration cites"
  else if o.of.contains id then o.wrong s!"lists `{id}` twice"
  else { o with of := o.of.insert id why }

/-- Reads the list: a reason on a line of its own that ends with a colon, then its
paragraphs, indented. A line that starts with `#` is a comment. -/
def outsideOf (text : String) (isParagraph isCited : String → Bool) : Outside := Id.run do
  let mut o : Outside := {}
  let mut why := ""
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    else if line.startsWith " " then
      if why.isEmpty then o := o.wrong s!"has paragraphs before a reason: {line}"
      o := (line.splitOn " ").filter (!·.isEmpty) |>.foldl (Outside.add isParagraph isCited why) o
    else if line.endsWith ":" then why := (line.dropEnd 1).toString
    else o := o.wrong s!"has a line that is neither a reason nor paragraphs: {line}"
  return o

/-- The status of a paragraph: what the citations give it, and `outside` when nothing cites
it and the list has it. -/
def Outside.status (o : Outside) (c : Cited) (id : String) : String :=
  let s := c.status id
  if s == "none" && o.of.contains id then "outside" else s

end ProofMap
