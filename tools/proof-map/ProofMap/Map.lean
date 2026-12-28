import ProofMap.Outside
import ProofMap.Output

/-!
# Assembling the map

Each chapter with the statuses of its paragraphs, each module, and the problems that fail the
map: a citation of no paragraph, a gap that no citation has, a wrong entry of the list of
paragraphs outside a proof, or a declaration resting on `sorry` or an axiom of the model's own.
-/

open Lean

namespace ProofMap

/-- The title of a chapter: its first line without the `#`. -/
def title (text : String) : String :=
  ((text.splitOn "\n").headD "").dropWhile (fun c => c == '#' || c == ' ') |>.toString

/-- Every chapter with its paragraphs, each with its status, the declarations citing it, what
their citations leave out, and why no theorem could state it, when none could. -/
def chaptersJson (dir : System.FilePath) (paras : Array Paragraph)
    (by_ : Std.HashMap String (Array Nat)) (c : Cited) (gaps : Gaps) (outside : Outside) :
    IO Json := do
  let files := (paras.map (·.chapter)).toList.eraseDups
  let mut out := #[]
  for f in files do
    let text ← IO.FS.readFile (dir / f)
    let ps := (paras.filter (·.chapter == f)).map fun p =>
      Json.mkObj <| [("id", toJson p.id), ("text", toJson p.text),
        ("by", toJson (by_[p.id]?.getD #[])), ("status", toJson (outside.status c p.id))]
        ++ (gaps.of[p.id]?.map fun g => [("missing", toJson g)]).getD []
        ++ (outside.of[p.id]?.map fun why => [("why", toJson why)]).getD []
    out := out.push (Json.mkObj [("file", toJson f), ("title", toJson (title text)),
      ("paragraphs", Json.arr ps)])
  return Json.arr out

/-- The modules of the model, each with its doc, its declarations, how many of them
`soundness` rests on, and how many only an unused check does. -/
def modulesJson (env : Environment) (decls : Array Decl) (r : Behind) : Json := Id.run do
  let mods := (decls.map (·.module)).toList.eraseDups
  let mut out := #[]
  for m in mods do
    let mine := (List.range decls.size).filter (decls[·]!.module == m)
    let needed := (mine.filter r.needed.contains).length
    let doc := (getModuleDoc? env m).bind (·[0]?) |>.map (·.doc)
    out := out.push <| Json.mkObj <| [("n", toJson (shown m)), ("f", toJson (fileOf m)),
      ("decls", toJson mine.length), ("r", toJson needed),
      ("w", toJson ((mine.filter r.all.contains).length - needed))]
      ++ (doc.map fun d => [("d", toJson d)]).getD []
  return Json.arr out

/-- The problems of the map. -/
def problems (decls : Array Decl) (bad : Array (Name × String)) (gaps : Gaps)
    (outside : Outside) : Array String :=
  bad.map (fun (n, w) => s!"{shown n} cites `{w}`, which is no paragraph of the Reference")
  ++ ((decls.filter (!·.axioms.isEmpty)).map fun d =>
    s!"{shown d.name} rests on {d.axioms.toList.map toString}")
  ++ gaps.problems ++ outside.problems

end ProofMap
