import Stilt.Format.Forms

/-!
# The walk of declarations, types and patterns
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-- A row with one list in brackets, which decides alone where it breaks. -/
def oneList (o c : Punct) (st : Style) (ks : List Kid) : Doc :=
  match split? o c ks with
  | some s => row s.before ++ (listed st s.opens s.inner s.closes).doc 0 ++ row s.after
  | none => row ks

/-! ## Signatures -/

/-- Whether a row begins with the `= ?` of a body still to write. -/
def isHole : List Kid → Bool
  | .leaf (.punct .eq) _ :: .leaf (.punct .question) _ :: _ => true
  | _ => false

/-- The part of a signature that goes on the line of its parameters when they do: what comes before
the limits and the body. -/
def tiedPart : List Kid → List Kid × List Kid
  | [] => ([], [])
  | k :: ks =>
    if k.isNode .limits || k.isNode .block || isHole (k :: ks) then ([], k :: ks)
    else (k :: (tiedPart ks).1, (tiedPart ks).2)

/-- A `where` clause that limits follow has no comma after its last bound. -/
def bareBounds (ks : List Kid) : List Kid :=
  ks.map fun
    | .node n f => .node n { f with doc := f.shape.bare.getD f.doc }
    | k => k

/-- A function's signature, and its body if it has one. Its list of parameters breaks before what
comes after it does. Its limits, if any, go on the line when the whole signature fits on it, and
otherwise on the next, a level in. -/
def signature (ks : List Kid) : Doc :=
  match split? .lparen .rparen ks with
  | none => row ks
  | some s =>
    let (tied, rest) := tiedPart s.after
    let front := row s.before
    let params := listed { kind := .tight } s.opens s.inner s.closes
    match rest with
    | .node .limits f :: rest =>
      let tied := row (bareBounds tied)
      .group false none 0 (front ++ params.doc tied.size ++ tied ++ .gap .soft ++ f.doc) ++ row rest
    | _ => front ++ params.doc (row tied).size ++ row tied ++ row rest

/-- A function type, whose limits are a part of it, as its row is. -/
def functionType (ks : List Kid) : Doc :=
  match split? .lparen .rparen ks with
  | none => row ks
  | some s =>
    let tied := tightRow s.after
    row s.before ++ (listed { kind := .tight } s.opens s.inner s.closes).doc tied.size ++ tied

/-- Limits on one line, or else one per line, the first with the `without`. -/
def limits (ks : List Kid) : Doc :=
  .group false none 0 (.all (ks.map fun k =>
    if k.isPunct .comma then row [k] ++ .gap .soft else row [k]))

/-- A row after its doc comments, each on a line of its own, given what makes the rest of it. -/
def documented (rest : List Kid → Doc) : List Kid → Doc
  | .leaf .doc w :: ks => w.as .word ++ .gap .always ++ .element ++ documented rest ks
  | ks => rest ks

/-! ## Files and items -/

/-- A file: its header, each of whose limits is on a line of its own, and its items. -/
def file (ks : List Kid) : Doc :=
  let header := ks.takeWhile (!·.isNode .item)
  let path := header.takeWhile (!·.isNode .limits)
  let begins (d : Doc) : Doc := .element ++ d
  let parts := (if path.isEmpty then [] else [begins (row path)])
    ++ (forms (ks.drop path.length)).map fun f => begins f.doc
  match parts with
  | [] => .nil
  | d :: ds => d ++ .all (ds.map (.gap .always ++ ·))

/-- An item: an import, an impl, a function that C gives or calls, or a declaration. -/
def item (ks : List Kid) : Doc :=
  if ks.any (·.is (.keyword .impl)) then withMembers ks
  else if ks.any (·.is (.keyword .extern)) then documented signature ks
  else documented row ks

/-- The fields of a record type in braces, on one line when the declaration fits on it, and
otherwise one per line. -/
def recordFields (o : Word) (inner : List Kid) (c : Word) : Doc :=
  let es := elements inner
  let last (w : Option Word) (atEnd : Bool) : Doc := match w with
    | some w => if atEnd then w.asLast else w.as .comma
    | none => if atEnd then lastComma else .nil
  let fields := es.mapIdx fun i (e, c) =>
    .gap .soft ++ .element ++ .flat (row e) ++ last c (i + 1 = es.length)
  .group false none 0 (o.as .brace ++ .all fields ++ .gap .soft ++ c.as .braceClose)

/-- The variants of a type, on one line when the declaration fits on it, and otherwise one per line,
each after its `|`. -/
def variants (ks : List Kid) : Doc :=
  .group true none 0 (.all (ks.mapIdx fun i k =>
    if k.isPunct .pipe || i = 0 then .gap .soft ++ .flat (row [k]) else .flat (row [k])))

def typeDecl (ks : List Kid) : Doc :=
  let front := ks.takeWhile (!·.isPunct .eq)
  let after := ks.drop front.length
  let head := row (front ++ after.take 1)
  match after.tail with
  | .leaf (.punct .lbrace) o :: rest =>
    match ends? (.leaf (.punct .lbrace) o :: rest) with
    | some (o, inner, c) => head ++ recordFields o inner c
    | none => row ks
  | rest => if isHole after then row ks else head ++ variants rest

/-- A variant, with its payload. -/
def variant (ks : List Kid) : Doc := oneList .lparen .rparen { kind := .tight } ks

def whereClause (ks : List Kid) : Form :=
  let bare := match ks.reverse with
    | .leaf (.punct .comma) w :: rest => if w.mayGo then rest.reverse else ks
    | _ => ks
  ⟨row ks, { bare := some (row bare) }⟩

/-- Constants and the functions of a trait. -/
def traitMember (ks : List Kid) : Doc :=
  if ks.any (·.is (.keyword .fn)) then signature ks else row ks

/-! ## Uses of macros

A group of a use is written as it is (macros.formatting). -/

/-- A use's path, its `!` and its groups. A block after the first group has a space before it. -/
def macroUse (ks : List Kid) : Doc :=
  .all (ks.map fun
    | .leaf (.punct .bang) w => .tok { text := w.text, kind := .closes, trivia := w.trivia
                                       spaced := some false }
    | .node n f => match f.doc with
      | .tok p => .tok { p with spaced := some (n = .brace) }
      | d => d
    | k => row [k])

/-- One group of a use. -/
def asWritten (ks : List Kid) : Doc :=
  match ks with
  | [.leaf _ w] =>
    .tok { text := w.text, kind := .closes, trivia := w.trivia, spaced := some false }
  | _ => row ks

/-! ## Types and patterns -/

def type (ks : List Kid) : Doc :=
  match ks with
  | .leaf (.punct .lparen) _ :: _ => oneList .lparen .rparen { kind := .opens, tuple := true } ks
  | _ =>
    if ks.any (·.isPunct .bang) then macroUse ks
    else rowAs (fun t w => if t = .punct .minus then .prefix else kindOf t w) false ks

/-- Alternatives, which break before each `|`. -/
def pattern (ks : List Kid) : Form :=
  match ks with
  | [.node _ f] => f
  | _ => (.group false none 0 (.all (ks.map fun k =>
      if k.isPunct .pipe then .gap .soft ++ row [k] else row [k])) : Doc)

/-- A `-` before a number, with the space that makes it a negation, if the source has one. -/
def minus (w : Word) : Doc := w.as (if w.apart then .spacedPrefix else .prefix)

def alt (ks : List Kid) : Form :=
  match ks with
  | [.leaf .lower w] => ⟨w.as .word, { name := some w }⟩
  | .leaf (.punct .minus) w :: ks => (minus w ++ row ks : Doc)
  | .leaf (.punct .lparen) _ :: _ => oneList .lparen .rparen { kind := .opens, tuple := true } ks
  | .leaf (.punct .lbracket) _ :: _ => oneList .lbracket .rbracket { kind := .opens } ks
  | _ =>
    if ks.any (·.isPunct .bang) then macroUse ks
    else if ks.any (·.isPunct .lparen) then oneList .lparen .rparen { kind := .tight } ks
    else oneList .lbrace .rbrace { kind := .brace } ks

/-- A field and its value. A value that is a variable with the field's name isn't written, unless a
comment stands before it. -/
def punned (ks : List Kid) : Form :=
  match ks with
  | [.leaf .lower f, .leaf (.punct .colon) c, .node _ v] =>
    match v.shape.name with
    | some w =>
      if w.text = f.text ∧ c.text = [':'] ∧ !c.trivia.comments ∧ !w.trivia.comments then
        f.as .word
      else row ks
    | none => row ks
  | _ => row ks

end Stilt.Format
