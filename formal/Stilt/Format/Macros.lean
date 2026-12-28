import Stilt.Format.Forms

/-!
# The walk of a macro's declaration

The patterns and templates of a macro are tokens, not expressions, so each is spaced by the one
before it, as code spaces the same tokens (macros.formatting). `Bit` keeps them apart from every
other form: `arm` spaces those of an arm.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-- Whether a group of braces holds a separator, or a group that does: it is laid out as a block. -/
def separated (bs : List Bit) : Bool :=
  go 0 bs || bs.any fun | .opens _ b => b | _ => false
where
  /-- Whether a separator stands outside the groups among some parts. -/
  go : (depth : Nat) → List Bit → Bool
    | _, [] => false
    | 0, .sep _ :: _ => true
    | d, .opens _ _ :: bs => go (d + 1) bs
    | d, .closes _ _ :: bs => go (d - 1) bs
    | d, _ :: bs => go d bs

/-- The parts of a group whose separators are those of a block, or not. -/
def inBlock (block : Bool) (bs : List Bit) : List Bit := go 0 bs
where
  go : (depth : Nat) → List Bit → List Bit
    | _, [] => []
    | 0, .sep _ :: bs => .sep block :: go 0 bs
    | d, .opens w b :: bs => .opens w b :: go (d + 1) bs
    | d, .closes w b :: bs => .closes w b :: go (d - 1) bs
    | d, b :: bs => b :: go d bs

/-- What a token does among its neighbours. -/
structure Stance where
  tightBefore : Bool := false
  tightAfter : Bool := false
  /-- Whether it ends an operand, so that a `(` after it applies to it. -/
  operand : Bool := false

/-- The last token written. -/
structure Last where
  tok : Tok
  last : Char
  stance : Stance

/-- The `<` still open, and whether a `|` opened a closure's parameters, in each open group. -/
structure Open where
  angles : Nat := 0
  bar : Bool := false

def endsOperand : Tok → Bool
  | .lower _ | .upper _ | .int _ | .float _ | .str _ => true
  | .keyword k => k ∈ [Keyword.true, .false, .self, .Self]
  | _ => false

/-- How a `<`, a `>`, a `>>` or a `|` stands: as a bracket that it opens or closes, or as an
operator. -/
def angleStance (p : Punct) (l : Option Last) (o : Open) : Stance × Open :=
  let after := l.any (·.stance.operand)
  let upper := l.any fun l => match l.tok with | .upper _ => true | _ => false
  if p = .lt ∧ upper then
    ({ tightBefore := true, tightAfter := true }, { o with angles := o.angles + 1 })
  else if (p = .gt ∨ p = .shr) ∧ 0 < o.angles then
    ({ tightBefore := true, operand := true },
      { o with angles := o.angles - if p = .shr then 2 else 1 })
  else if p = .pipe ∧ o.bar then ({ tightBefore := true }, { o with bar := false })
  else if p = .pipe ∧ !after then ({ tightAfter := true }, { o with bar := true })
  else ({}, o)

/-- How a token stands after the last one. -/
def stance (w : Word) (repeats : Bool) (l : Option Last) (o : Open) : Stance × Open :=
  let after := l.any (·.stance.operand)
  let was (p : Punct) := l.any (·.tok = .punct p)
  let lower := l.any fun l => match l.tok with | .lower _ => true | _ => false
  let int := l.any fun l => match l.tok with | .int _ => true | _ => false
  match w.tok with
  | .strHead _ => ({ tightAfter := true }, o)
  | .strMid _ => ({ tightBefore := true, tightAfter := true }, o)
  | .strTail _ => ({ tightBefore := true, operand := true }, o)
  | .format _ => ({ tightBefore := true }, o)
  | .punct p =>
    match p with
    | .bang => ({ tightBefore := lower, tightAfter := true }, o)
    | .dollar | .atSign => ({ tightAfter := true }, o)
    | .lparen | .lbracket =>
      ({ tightBefore := after || l.any (·.tok = .keyword .fn) || was .bang, tightAfter := true }, o)
    | .rparen | .rbracket | .question => ({ tightBefore := true, operand := true }, o)
    | .rbrace => ({ tightBefore := was .lbrace, operand := true }, o)
    | .comma | .colon | .semi => ({ tightBefore := true }, o)
    | .dot => ({ tightBefore := !int, tightAfter := true }, o)
    | .dotDot | .dotDotEq => ({ tightBefore := after, tightAfter := true }, o)
    | .minus => (if after then {} else { tightAfter := !w.apart }, o)
    | .star | .plus => (if repeats then { tightBefore := true, operand := true } else {}, o)
    | .lt | .gt | .shr | .pipe => angleStance p l o
    | _ => ({}, o)
  | t => ({ operand := endsOperand t }, o)

/-- The characters of operators, two of which could read as another. -/
def isOperatorChar (c : Char) : Bool := (text% "+-*/%=<>!&|^.:?@~#").contains c

/-- Whether a space goes between the last token and the next. -/
def spacedAfter (l : Last) (s : Stance) (w : Word) : Bool :=
  let first := w.text.headD ' '
  if l.last = '{' ∧ first = '{' ∨ l.last = '}' ∧ first = '}' then true
  else if w.tok = .punct .rbrace then l.tok ≠ .punct .lbrace
  else !(l.stance.tightAfter || s.tightBefore) || isOperatorChar l.last && isOperatorChar first

/-- Whether a newline just before a token separates it from what is before it. -/
def beginsLine (t : Tok) : Bool :=
  t ∉ [Tok.punct .dot, .punct .pipe, .keyword .else, .keyword .catch]

/-- The first token of some parts. -/
def firstTok : List Bit → Option Tok
  | .tok w _ :: _ | .opens w _ :: _ | .closes w _ :: _ => some w.tok
  | .sep _ :: bs | .form _ :: bs => firstTok bs
  | [] => none

/-- Writes the parts of an arm, and gives the last token. `opens` holds the state of each open
group, the innermost first. A separator is a line break where that separates
(lexical.terminator-insertion) in a block, and a `;` elsewhere. -/
def arm : List Open → Option Last → List Bit → Doc × Option Last
  | _, l, [] => (.nil, l)
  | os, l, b :: bs =>
    let one (w : Word) (repeats : Bool) (o : Open) : Doc × Last × Open :=
      let (s, o) := stance w repeats l o
      (.tok { text := w.text, kind := .closes, role := roleOf w.tok, trivia := w.trivia
              spaced := some (l.any (spacedAfter · s w)) },
        ⟨w.tok, w.text.getLast?.getD ' ', s⟩, o)
    let o := os.headD {}
    match b with
    | .form d =>
      let (rest, last) := arm os l bs
      (d ++ rest, last)
    | .tok w repeats =>
      let (d, l, o) := one w repeats o
      let (rest, last) := arm (o :: os.tail) (some l) bs
      (d ++ rest, last)
    | .opens w block =>
      let (d, l, o) := one w false o
      let (rest, last) := arm ({} :: o :: os.tail) (some l) bs
      (d ++ (if block then .gap .always ++ .element else .nil) ++ rest, last)
    | .closes w block =>
      let (d, l, _) := one w false o
      let (rest, last) := arm os.tail (some l) bs
      ((if block then .gap .always else .nil) ++ d ++ rest, last)
    | .sep block =>
      let line := block && l.any (·.tok.endsExpression) && (firstTok bs).any beginsLine
      let next : Doc := if block then .gap .always ++ .element else .nil
      if line then
        let (rest, last) := arm os l bs
        (next ++ rest, last)
      else
        let (d, l, _) := one { tok := .punct .semi, text := [';'] } false o
        let (rest, last) := arm os (some l) bs
        (d ++ next ++ rest, last)

/-- The arms of a macro, each on a line of its own. A `;` ends one whose last token doesn't end a
statement, but for the last. -/
def armLines : List (List Bit) → List Doc
  | [] => []
  | bs :: rest =>
    let (d, l) := arm [{}] none bs
    let ends := l.any (·.tok.endsExpression)
    let semi : Doc := if rest.isEmpty || ends then .nil
      else .tok { text := [';'], kind := .closes, spaced := some false }
    (d ++ semi) :: armLines rest

/-! ## The parts of an arm -/

/-- The parts of a row, none of whose brackets is a group's. -/
def bitsOf (repeats : Bool) (ks : List Kid) : List Bit :=
  ks.flatMap fun
    | .node _ f => f.bits
    | .sep => [.sep false]
    | .leaf t w => [.tok w (repeats && (t = .punct .star || t = .punct .plus))]

/-- A group: a row between the brackets that begin and end it. -/
def groupBits (ks : List Kid) : List Bit :=
  match ends? ks with
  | some (o, inner, c) =>
    let inner := bitsOf false inner
    let block := o.tok = .punct .lbrace && separated inner
    .opens o block :: inBlock block inner ++ [.closes c block]
  | none => bitsOf false ks

/-- A repetition, a fragment, a group or a token, of a pattern or of a template. -/
def matcherBits (ks : List Kid) : List Bit :=
  match ks with
  | .leaf (.punct .dollar) _ :: _ =>
    -- A `;` here separates the repetition's parts.
    ks.flatMap fun
      | .sep => [.tok { tok := .punct .semi, text := [';'] } false]
      | k => bitsOf true [k]
  | k :: _ :: _ => if k.opens then groupBits ks else bitsOf false ks
  | _ => bitsOf false ks

/-- An arm: the group of its pattern, and what comes after. -/
def armBits (ks : List Kid) : List Bit :=
  let (front, rest) := ks.span (!·.closes)
  groupBits (front ++ rest.take 1) ++ bitsOf false (rest.drop 1)

/-- A macro's declaration, each arm on a line of its own. -/
def syntaxForm (ks : List Kid) : Doc :=
  match split? .lbrace .rbrace ks with
  | some s =>
    let ds := armLines ((forms s.inner).map (·.bits))
    row s.before ++ s.opens.as .brace ++ .all (ds.map (.gap .always ++ .element ++ ·))
      ++ (if ds.isEmpty then .nil else .gap .always) ++ s.closes.as .braceClose ++ row s.after
  | none => row ks

end Stilt.Format
