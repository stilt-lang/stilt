import Stilt.Format.Walk
import Stilt.Grammar.Parts

/-!
# `stilt-syntax`

The model's lexer and parser as a program, for `just formal-syntax`.

`parse --sexp PATH` answers as the reference interpreter and the compiler do: the syntax tree
of each file, or, with the status 1, the syntax errors of each on standard error
(errors.part-reports). `fmt FILE…` writes the canonical text of each file (syntax.format) beside
it, as `FILE.model`, for the comparison with `stilt fmt`. `productions` prints the productions of `Stilt.Grammar.production` in
the notation of the Reference's syntax chapter (syntax.notation), for `stilt-grammar model` to
compare with the chapter's.
-/

open Stilt.Lexical Stilt.Grammar

/-! ## Parsing -/

/-- The line and the column of a place in a text, both counted from 1. -/
def lineColumn (cs : Text) (offset : Nat) : Nat × Nat :=
  let before := (cs.take offset).reverse
  (before.count '\n' + 1, (before.takeWhile (· ≠ '\n')).length + 1)

/-- The place of the byte `i` of a file that isn't valid source text (lexical.source-text). -/
def byteLineColumn (b : ByteArray) (i : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut column := 1
  for x in b.toList.take i do
    if x = 10 then
      line := line + 1
      column := 1
    -- The bytes that go on with a character count for none.
    else if x &&& 0xC0 ≠ 0x80 then column := column + 1
  return (line, column)

/-- Whether the error `e`, the one of index `i` in a file, is at the separator before a comment that
follows a token directly, as in `f()/// a`. Both are placed there. A space before the comment changes
no token and tells them apart. -/
def beforeComment (cs : Text) (i : Nat) (e : Stilt.Grammar.Error) : Bool :=
  let (before, after) := cs.splitAt e.offset
  (fileErrors (before ++ ' ' :: after))[i]?.any (·.offset = e.offset)

/-- Where an error is shown. An inserted terminator is on the line of the token before it, and the
Reference leaves its column open (lexical.terminator-positions): the implementations show the column
where that token begins. -/
def shown (cs : Text) (i : Nat) (e : Stilt.Grammar.Error) : Nat :=
  let o := lineStart cs e.line
  let ts := place o e.line (lex (lineText cs e.line)).1
  let written := (ts.any (·.offset = e.offset))
    || (text% "///").isPrefixOf (cs.drop e.offset) && !beforeComment cs i e
  -- No separator is read before the end of the file, which is just after the last token.
  let ends := (lex cs).2.isNone && (endOfFile (placed cs)).1 = e.offset
  if e.code ≠ "E0100" ∨ written ∨ ends then e.offset
  else ((ts.find? (·.stop = e.offset)).map (·.offset)).getD e.offset

/-- A file's tree, or its errors, each with its line and its column. -/
def answer (b : ByteArray) : Except (List (String × Nat × Nat)) Text :=
  match Source.read b with
  | .error i => .error [("E0001", byteLineColumn b i)]
  | .ok cs =>
    match parseFile cs with
    | .tree f => .ok (printFile f)
    | .error _ => .error ((fileErrors cs).mapIdx fun i e =>
      (e.code, lineColumn cs (shown cs i e)))

/-- The packages that the manifests of a program name by path, from the one in `dir` on, each a
folder of the program (packages.path-dependencies). `seen` holds those already read. The manifest is
read as the lines that hold a `path = "…"`, and not as TOML. -/
partial def packages (root : System.FilePath) (dir : List String) (seen : List (List String)) :
    IO (List (List String)) := do
  if dir ∈ seen then return seen
  let manifest := dir.foldl (· / ·) root / "stilt.toml"
  if !(← manifest.pathExists) then return seen
  let mut seen := dir :: seen
  for line in (← IO.FS.readFile manifest).splitOn "\n" do
    if let _ :: rest :: _ := line.splitOn "path = \"" then
      let parts := ((rest.splitOn "\"").headD "").splitOn "/"
      let path := parts.foldl (init := dir) fun d p =>
        if p = ".." then d.dropLast else if p = "." || p = "" then d else d ++ [p]
      seen ← packages root path seen
  return seen

/-- The files of a program with their names in it: the file itself, the `.lt` files of a folder
(program.forms), or those under the `src` folder of a package and of each that it depends on. A
name that starts with `.` counts for nothing (program.module-names). -/
def sources (path : System.FilePath) : IO (Array (System.FilePath × String)) := do
  if !(← path.isDir) then return #[(path, path.toString)]
  let found ← packages path [] []
  let roots := if found.isEmpty then [[]] else found.map (· ++ ["src"])
  let hidden (f : System.FilePath) := ((f.fileName.getD "").toList.head? = some '.' : Bool)
  let mut files := #[]
  for root in roots do
    let folder := root.foldl (· / ·) path
    if ← folder.isDir then
      for f in ← folder.walkDir fun f => return !hidden f do
        if f.extension = some "lt" && !hidden f then
          files := files.push (f, (f.toString.drop (path.toString.length + 1)).toString)
  return files.qsort (·.2 < ·.2)

def parse (path : System.FilePath) : IO UInt32 := do
  let mut trees := ""
  let mut failed := false
  for (file, name) in ← sources path do
    match answer (← IO.FS.readBinFile file) with
    | .ok tree => trees := trees ++ s!"(file {repr name} {String.ofList tree})\n"
    | .error errors =>
      failed := true
      for (code, line, column) in errors do
        IO.eprintln s!"{name}:{line}:{column}: {code}: a syntax error"
  if !failed then IO.print trees
  return if failed then 1 else 0

/-! ## Formatting -/

/-- What is wrong with the canonical text `out` of a source: that it has another tree, or that
formatting it again changes it. -/
def faults (cs out : Text) : List String :=
  let tree := match parseFile cs, parseFile out with
    | .tree f, .tree g => if printFile f = printFile g then [] else ["another tree"]
    | _, _ => ["no tree"]
  tree ++ if Stilt.Format.format out = some out then [] else ["a second pass changes it"]

/-- Writes the canonical text of each file beside it, and says what is wrong with it. A file with a
syntax error has none. -/
def formatFiles (paths : List String) : IO UInt32 := do
  let mut failed := false
  for path in paths do
    let text := match Source.read (← IO.FS.readBinFile path) with
      | .ok cs => (Stilt.Format.format cs).map fun out => (out, faults cs out)
      | .error _ => none
    match text with
    | some (out, wrong) =>
      IO.FS.writeFile (path ++ ".model") (String.ofList out)
      for w in wrong do
        failed := true
        IO.eprintln s!"{path}: {w}"
    | none =>
      failed := true
      IO.eprintln s!"{path}: a syntax error"
  return if failed then 1 else 0

/-! ## The productions -/

/-- A level's number in the table of expressions.precedence. -/
def levelNumber : Level → Nat
  | .fallback => 13 | .or => 12 | .and => 11 | .compare => 10 | .bitOr => 9 | .bitXor => 8
  | .bitAnd => 7 | .shift => 6 | .add => 5 | .mul => 4

/-- The chapter's name of a production. The levels of `expr` have their numbers in the table of
precedence, the prefix operators have theirs, and what a head is made of ends with `_h`. -/
def nameOf : Name → String
  | .file => "file" | .item => "item" | .inherentMember => "inherent_member"
  | .implMember => "trait_impl_member" | .limits => "limits" | .fn => "fn"
  | .generics => "generics" | .generic => "generic" | .bound => "bound"
  | .whereClause | .implWhere => "where" | .whereBound | .nextBound => "where_bound"
  | .typeDecl => "type_decl" | .field => "field" | .variant => "variant" | .payload => "payload"
  | .trait => "trait" | .traitMember => "trait_member" | .const => "const" | .test => "test"
  | .effect => "effect" | .operation => "operation" | .syntax => "syntax"
  | .macroArm => "macro_arm" | .matcher => "matcher" | .templateItem => "t_item"
  | .paren => "paren" | .bracket => "bracket" | .brace => "brace" | .macro => "macro"
  | .type => "type" | .fnType => "fn_type" | .effectRef => "effect_ref" | .row => "row"
  | .pattern => "pattern" | .alt => "alt" | .fieldPattern => "field_pattern" | .block => "block"
  | .stmt => "stmt" | .quote => "quote" | .splice => "q_splice" | .spread => "q_spread"
  | .fieldInit => "field_init" | .if => "if" | .matchArm => "match_arm" | .iterable => "iterable"
  | .expr .fallback h => "expr" ++ head h
  | .expr l h => s!"expr_{levelNumber l}" ++ head h
  | .unary h => "expr_3" ++ head h
  | .postfix h => "postfix" ++ head h
  | .catchArm h => "catch_arm" ++ head h
where
  head (h : Bool) : String := if h then "_h" else ""

/-- How the chapter writes a terminal. The two halves of a `>>` are one token, and the end of a
file is written nowhere. -/
def terminalOf : Term → String
  | .punct p => quoted p.text | .keyword k => quoted k.text | .word w => quoted w.text
  | .lower | .pathStart | .lowerColon => "lower"
  | .upper | .upperColon => "Upper"
  | .wildcard => "\"_\"" | .int => "INT" | .float => "FLOAT" | .str => "STRING"
  | .strHead => "STRING_HEAD" | .strMid => "STRING_MID" | .strTail => "STRING_TAIL"
  | .format => "FORMAT" | .doc => "DOC" | .sep => "SEP" | .token => "TOKEN"
  | .close => "\">\"" | .firstHalf => "\">>\"" | .secondHalf | .endOfFile => ""
  | .recordBrace | .armsBrace => "\"{\"" | .withoutBrace => "\"without\""
  | .splice | .spread => "\"$\""
where
  quoted (w : Text) : String := "\"" ++ String.ofList w ++ "\""

/-- A right-hand side in the chapter's notation. -/
def sideOf : Rx Term Name → String
  | .eps => ""
  | .sym (.term t) => terminalOf t
  | .sym (.node n) => nameOf n
  | .seq a b => sideOf a ++ " " ++ sideOf b
  | .alt a .eps => "[ " ++ sideOf a ++ " ]"
  | .alt a b => "( " ++ sideOf a ++ " | " ++ sideOf b ++ " )"
  | .star a => "{ " ++ sideOf a ++ " }"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["parse", "--sexp", path] => parse path
  | "fmt" :: paths => formatFiles paths
  | ["productions"] =>
    for n in Name.all do
      IO.println s!"{nameOf n} = {sideOf (production n)} ;"
    return 0
  | _ =>
    IO.eprintln "usage: stilt-syntax (parse --sexp PATH | fmt FILE… | productions)"
    return 2
