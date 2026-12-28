import Stilt.Format.Exprs

/-!
# The walk of first forms, fields, calls and indexes
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-! ## First forms -/

/-- The names at the start of a row that `.` joins, and the rest. -/
def pathOf : List Kid → List Kid × List Kid
  | a :: .leaf (.punct .dot) d :: b :: ks =>
    match b with
    | .leaf .lower _ | .leaf .upper _ =>
      let (p, rest) := pathOf (b :: ks)
      (a :: .leaf (.punct .dot) d :: p, rest)
    | _ => ([a], .leaf (.punct .dot) d :: b :: ks)
  | a :: ks => ([a], ks)
  | [] => ([], [])

/-- A form that ends with its first block, and the rest of the row. -/
def toBlock (f : List Kid → Doc) (ks : List Kid) : Form × List Kid :=
  let (front, rest) := atBlock ks
  (f (front ++ rest.take 1), rest.drop 1)

/-- A form that ends with its first `}`, and the rest of the row. -/
def toBrace (f : List Kid → Doc) (ks : List Kid) : Form × List Kid :=
  let (front, rest) := ks.span (!·.isPunct .rbrace)
  (f (front ++ rest.take 1), rest.drop 1)

/-- A form that a keyword begins, and the rest of the row. -/
def keywordForm (k : Keyword) (w : Word) (ks rest : List Kid) : Form × List Kid :=
  match k with
  | .match => toBrace matchForm ks
  | .handler => toBrace handlerForm ks
  | .while | .for => toBlock headed ks
  | .loop | .with | .when | .unsafe => toBlock row ks
  | .comptime =>
    let (f, after) := match rest with
      | .leaf (.keyword .match) _ :: _ => toBrace matchForm rest
      | .leaf (.keyword .for) _ :: _ => toBlock headed rest
      | _ => (row (rest.take 1), rest.drop 1)
    ((w.as .word ++ f.doc : Doc), after)
  | .true | .false => (⟨w.as .word, { literal := true }⟩, rest)
  | _ => (w.as .word, rest)

/-- A form in brackets, and the rest of the row. -/
def bracketed (o c : Punct) (st : Style) (ks : List Kid) : Form × List Kid :=
  match split? o c ks with
  | some s => ((row s.before ++ (listed st s.opens s.inner s.closes).doc 0 : Doc), s.after)
  | none => (row ks, [])

/-- A name, a struct literal, or a use of a macro, and the rest of the row. -/
def named (w : Word) (ks rest : List Kid) : Form × List Kid :=
  let (path, after) := pathOf ks
  match after with
  | .leaf (.punct .lbrace) _ :: _ => bracketed .lbrace .rbrace { kind := .brace } ks
  | .leaf (.punct .bang) _ :: .node _ _ :: .node .brace _ :: rest =>
    (macroUse (path ++ (after.take 3)), rest)
  | .leaf (.punct .bang) _ :: .node _ _ :: rest => (macroUse (path ++ (after.take 2)), rest)
  | _ => (⟨w.as .word, { name := some w }⟩, rest)

/-- An interpolated string, which stays on one line, and the rest of the row. -/
def interpolated (ks : List Kid) : Form × List Kid :=
  let (front, rest) := ks.span (!·.is .strTail)
  (⟨.flat (row (front ++ rest.take 1)), { literal := true, quoted := true }⟩, rest.drop 1)

/-- The first form of a row, and the rest. -/
def primary (ks : List Kid) : Form × List Kid :=
  match ks with
  | [] => (Doc.nil, [])
  | .node _ f :: rest => (f, rest)
  | .sep :: rest => (Doc.nil, rest)
  | .leaf t w :: rest =>
    match t with
    | .punct .lparen => bracketed .lparen .rparen { kind := .opens, tuple := true } ks
    | .punct .lbracket => bracketed .lbracket .rbracket { kind := .opens, fill := true } ks
    | .punct .dot => ((w.as (if (rest.take 1).any (·.based) then .keyDotBased else .keyDot)
        ++ row (rest.take 1) : Doc), rest.drop 1)
    | .int => (⟨w.as .number, { literal := true, number := true }⟩, rest)
    | .float => (⟨w.as .word, { literal := true, number := true }⟩, rest)
    | .str => (⟨w.as .word, { literal := true, quoted := true }⟩, rest)
    | .strHead => interpolated ks
    | .recordBrace =>
      -- The brace is no plain `{`, which would begin a block.
      match rest.span (!·.isPunct .rbrace) with
      | (inner, .leaf _ c :: rest) => ((listed { kind := .brace } w inner c).doc 0, rest)
      | _ => (row ks, [])
    | .keyword .Self => named w ks rest
    | .keyword k => keywordForm k w ks rest
    | .lower | .upper => named w ks rest
    | _ => (w.as (kindOf t w), rest)

/-! ## Chains of calls -/

/-- What applies to the form before it. -/
inductive Link where
  | field (d : Doc)
  /-- A call, and the token of it that a chain keeps on its line, when it holds an argument. -/
  | call (d : Doc) (hug : Option Nat)
  | index (d : Doc)

def Link.doc : Link → Doc
  | field d | call d _ | index d => d

def Link.isCall : Link → Bool
  | call _ _ => true
  | _ => false

/-- The fields, calls and indexes of a row. `fuel` is at least its length. -/
def links : (fuel : Nat) → List Kid → List Link
  | 0, ks => [.index (row ks)]
  | fuel + 1, ks =>
    match ks with
    | .leaf (.punct .dot) w :: k :: rest =>
      .field (w.as (if k.based then .dotBased else if k.is .int then .dotNumber else .dot)
        ++ row [k]) :: links fuel rest
    | .leaf (.punct .lparen) _ :: _ =>
      match split? .lparen .rparen ks with
      | some s =>
        let l := listed { kind := .tight, args := true } s.opens s.inner s.closes
        .call (row s.before ++ l.doc 0) l.hug :: links fuel s.after
      | none => [.index (row ks)]
    | .leaf (.punct .lbracket) o :: rest =>
      let (inner, rest) := rest.span (!·.isPunct .rbracket)
      .index (o.as .tight ++ row inner ++ row (rest.take 1)) :: links fuel (rest.drop 1)
    | [] => []
    | _ => [.index (row ks)]

/-- A form and what applies to it. With two calls or more, it is a group that breaks before each `.`
from that of the first call on. When it doesn't fit, it keeps its line up to the arguments of its
last call, if that fits. -/
def postfixForm (ks : List Kid) : Form :=
  let (f, rest) := primary ks
  let ls := links (rest.length + 1) rest
  if ls.isEmpty then f
  else if (ls.filter (·.isCall)).length < 2 then Doc.all (f.doc :: ls.map (·.doc))
  else
    let root := (ls.takeWhile (!·.isCall)).length - 1
    let ds := ls.mapIdx fun i l =>
      match l with
      | .field d => if root ≤ i then .gap .soft ++ d else d
      | l => l.doc
    let before := f.doc.size + (ls.dropLast.map (·.doc.size)).sum
    let hug := match ls.getLast? with
      | some (.call _ h) => h.map (before + ·)
      | _ => none
    (.group false hug 0 (.all (f.doc :: ds)) : Doc)

end Stilt.Format
