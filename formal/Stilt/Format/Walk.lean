import Stilt.Format.Postfix
import Stilt.Format.Macros

/-!
# The formatter

`form` gives the layout of each production from its row, and `format` the canonical text of a file
(syntax.format): the source is parsed, its tree is dressed with the words of the source, walked and
laid out. `just formatter` compares it with `stilt fmt` on the pairs of `tests/format/`.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-- The layout of a production, from its row. -/
def form (n : Name) (ks : List Kid) : Form :=
  match n with
  | .item => item ks
  | .limits => limits ks
  | .fn | .macro => signature ks
  | .trait | .effect => withMembers ks
  | .traitMember => documented traitMember ks
  | .operation => documented signature ks
  | .inherentMember | .implMember => documented row ks
  | .typeDecl => typeDecl ks
  | .variant => variant ks
  | .whereClause => whereClause ks
  | .syntax => syntaxForm ks
  | .macroArm => ⟨row ks, { bits := some (armBits ks) }⟩
  | .matcher | .templateItem => ⟨row ks, { bits := some (matcherBits ks) }⟩
  | .paren | .bracket | .brace => asWritten ks
  | .type => type ks
  | .fnType => functionType ks
  | .row => tightRow ks
  | .pattern => pattern ks
  | .alt => alt ks
  | .fieldPattern | .fieldInit => punned ks
  | .block => block ks
  | .stmt => stmt ks
  | .splice | .spread => splice ks
  | .if => ifForm ks
  | .catchArm _ => catchArm ks
  | .iterable => rowAs (fun t w => if t = .punct .dotDot then .range else kindOf t w) false ks
  | .expr .fallback _ => fallback ks
  | .expr _ _ => level ks
  | .unary _ => unary ks
  | .postfix _ => postfixForm ks
  | .generics | .generic | .bound | .implWhere | .whereBound | .nextBound | .field | .payload
  | .const | .test | .effectRef | .quote | .matchArm | .file => row ks

/-- The parts of a row of trees, each production with its layout. -/
def walk : Forest Term Name Word → List Kid
  | .nil => []
  | .leaf .sep _ r => .sep :: walk r
  | .leaf .endOfFile _ r => walk r
  | .leaf t w r => .leaf t w :: walk r
  | .node n k r => .node n (form n (walk k)) :: walk r

/-- The canonical text of a tree of words, given as the row of its file. Nothing of where the source
broke its lines is in it. `last` stands after the last token. -/
def layOut (f : Forest Term Name Word) (last : Trivia) : Text :=
  render last none {} ((file (walk f)).items {}).1

/-- The canonical text of a file, if it has no syntax error. The tree has every token of the source,
so no mark is left. -/
def format (cs : Text) : Option Text :=
  match parseFile cs with
  | .tree f =>
    match dress cs false f (marksOf cs).1 with
    | (g, []) => some (layOut g (marksOf cs).2.trivia)
    | _ => none
  | .error _ => none

end Stilt.Format
