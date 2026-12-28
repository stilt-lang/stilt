import Stilt.Grammar.Parts
import Stilt.Grammar.Reports.Causes
import Stilt.Recovery.Order

/-!
# The order of a program's diagnostics

`listing` lists the diagnostics of a program (errors.order): those of its manifests, then those of
each declaration, after those of the declarations that it names. `declared` cuts the sorted
diagnostics of a program's files into declarations, by the lines on which these start.

`listing_perm` says that each diagnostic is listed once, `cause_first` that what a declaration
reports comes before what the ones that name it report, and `listing_plain` that where nothing
names a later declaration, the order is that of files, positions and codes.
-/

namespace Stilt.Grammar.Reports

open Stilt.Lexical Stilt.Recovery

/-! ## Listing -/

/-- A declaration that has diagnostics. -/
structure Declared where
  /-- What the lines that begin it declare. -/
  names : List Text
  /-- The words of its text. -/
  words : List Text
  /-- Its diagnostics, in order. -/
  found : List Observed

/-- The declarations that one names: those that have the name of a word of its text, whatever the
word means there. -/
def namesOf (ds : List Declared) (i : Nat) : List Nat :=
  match ds[i]? with
  | some d => (List.range ds.length).filter fun j =>
      (ds[j]?.map (·.names)).any (·.any (d.words.contains ·))
  | none => []

/-- The diagnostics of the declaration `i`. -/
def foundAt (ds : List Declared) (i : Nat) : List Observed := (ds[i]?.map (·.found)).getD []

/-- The diagnostics of a program, a cause before what it may have caused (errors.order). -/
def listing (manifests : List Observed) (ds : List Declared) : List Observed :=
  manifests.mergeSort Observed.le ++ (causesFirst (namesOf ds) ds.length).flatMap (foundAt ds)

theorem namesOf_lt {ds : List Declared} : ∀ i, ∀ j ∈ namesOf ds i, j < ds.length := by
  intro i j h
  unfold namesOf at h
  split at h
  · exact List.mem_range.1 (List.mem_filter.1 h).1
  · cases h

theorem mem_namesOf {ds : List Declared} {i j : Nat} {d e : Declared} (hd : ds[i]? = some d)
    (he : ds[j]? = some e) : j ∈ namesOf ds i ↔ ∃ w ∈ d.words, w ∈ e.names := by
  have hj : j < ds.length := (List.getElem?_eq_some_iff.1 he).1
  simp only [namesOf, hd, List.mem_filter, List.mem_range, hj, he, true_and, Option.map_some,
    Option.any_some, List.any_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨w, h, h'⟩ => ⟨w, h', h⟩, fun ⟨w, h, h'⟩ => ⟨w, h', h⟩⟩

theorem flatMap_range (ds : List Declared) :
    (List.range ds.length).flatMap (foundAt ds) = ds.flatMap (·.found) := by
  have : (List.range ds.length).map (foundAt ds) = ds.map (·.found) := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have : i < ds.length := by simpa using h
    simp [foundAt, this]
  rw [List.flatMap_def, this, List.flatMap_def]

/-- **Each diagnostic is listed once** (errors.order). -/
theorem listing_perm (ms : List Observed) (ds : List Declared) :
    (listing ms ds).Perm (ms ++ ds.flatMap (·.found)) := by
  refine (List.mergeSort_perm ms _).append ?_
  rw [← flatMap_range]
  exact (causesFirst_perm namesOf_lt).flatMap_right _

/-- **A cause comes before what it may have caused** (errors.order): when a word of the declaration
`d` is the name of `e`, every diagnostic of `e` comes before every one of `d`, unless `e` leads back
to `d`, by the names in it. -/
theorem cause_first {ms : List Observed} {ds : List Declared} {i j : Nat} {d e : Declared}
    {w : Text} (hd : ds[i]? = some d) (he : ds[j]? = some e) (hw : w ∈ d.words) (hn : w ∈ e.names)
    (hc : ¬Reaches (namesOf ds) j i) :
    ∃ a b c, listing ms ds = a ++ e.found ++ b ++ d.found ++ c := by
  have hi : i ∈ causesFirst (namesOf ds) ds.length :=
    (mem_causesFirst namesOf_lt).2 (List.getElem?_eq_some_iff.1 hd).1
  obtain ⟨a, c, h⟩ := List.append_of_mem hi
  have hj := (causes_before namesOf_lt h ((mem_namesOf hd he).2 ⟨w, hw, hn⟩)).resolve_right hc
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hj
  refine ⟨ms.mergeSort Observed.le ++ a.flatMap (foundAt ds), b.flatMap (foundAt ds),
    c.flatMap (foundAt ds), ?_⟩
  simp [listing, h, foundAt, hd, he]

/-- **Of the declarations of a cycle, the first one visited comes last** (errors.order). -/
theorem cycle_listed {ms : List Observed} {ds : List Declared} {u v : List Nat} {i j : Nat}
    {d e : Declared} (hd : ds[i]? = some d) (he : ds[j]? = some e)
    (hv : visited (namesOf ds) ds.length = u ++ i :: v)
    (hu : ∀ c ∈ u, ¬Cyclic (namesOf ds) i c) (hc : Cyclic (namesOf ds) i j) (hne : j ≠ i) :
    ∃ a b c, listing ms ds = a ++ e.found ++ b ++ d.found ++ c := by
  obtain ⟨a, c, h, hj⟩ := cycle_last namesOf_lt hv hu hc hne
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hj
  refine ⟨ms.mergeSort Observed.le ++ a.flatMap (foundAt ds), b.flatMap (foundAt ds),
    c.flatMap (foundAt ds), ?_⟩
  simp [listing, h, foundAt, hd, he]

/-! ## Declarations -/

/-- The words of a text: its longest runs of letters, digits and `_`. -/
def wordsIn : (run : Text) → Text → List Text
  | run, [] => if run = [] then [] else [run]
  | run, c :: cs =>
    if isWordChar c then wordsIn (run ++ [c]) cs
    else if run = [] then wordsIn [] cs
    else run :: wordsIn [] cs

/-- The rows of the productions named `ns` in a row of trees. -/
def rowsOf (ns : List Name) : Forest Term Name Seen → List (Forest Term Name Seen)
  | .nil => []
  | .leaf _ _ r => rowsOf ns r
  | .node n k r => if n ∈ ns then k :: rowsOf ns r else rowsOf ns r

/-- The first name in a row. -/
def firstName : Forest Term Name Seen → List Text
  | .nil => []
  | .leaf t a r => if t = .lower ∨ t = .upper then [spell a.tok] else firstName r
  | .node _ _ r => firstName r

/-- What an item or a member declares. An import, an impl and a test declare no name. -/
def declares (k : Forest Term Name Seen) : List Text :=
  let ts := k.yield.map (·.tok)
  if ts.any (· ∈ [Tok.keyword .impl, .keyword .use]) && !ts.contains (.keyword .fn) then []
  else match rowsOf [.fn, .typeDecl, .trait, .const, .syntax, .macro, .effect, .test] k with
    | d :: _ => firstName d
    | [] => if (rowsOf [.inherentMember, .implMember] k).isEmpty then firstName k else []

/-- The line on which a row begins, after its doc comments. -/
def firstLine (k : Forest Term Name Seen) : Nat := ((k.yield.find? (!isDoc ·)).map (·.line)).getD 1

/-- The lines on which declarations start, with what each declares: a declaration, after the lines
before it that belong to none, from `after` on. -/
def startsOf (after : Nat) (k : Forest Term Name Seen) : List (Nat × List Text) :=
  [(min after (firstLine k), []), (firstLine k, declares k)]

/-- The starts of some rows, the lines from `after` on being before the first. -/
def startsOfAll : (after : Nat) → List (Forest Term Name Seen) → List (Nat × List Text)
  | _, [] => []
  | after, k :: ks =>
    startsOf after k ++ startsOfAll (((k.yield.getLast?.map (·.line)).getD after) + 1) ks

/-- The members of an impl or a trait. -/
def membersOf (k : Forest Term Name Seen) : List (Forest Term Name Seen) :=
  rowsOf [.inherentMember, .implMember] k ++ (rowsOf [.trait] k).flatMap (rowsOf [.traitMember])

/-- The line of the brace that opens a row's members. -/
def braceLine (k : Forest Term Name Seen) : Nat :=
  ((k.yield.find? (·.tok = .punct .lbrace)).map (·.line)).getD 0

/-- The starts in a part of a file: those of its item and of its members, or one for a part with a
syntax error, its doc comments and its members included. -/
def startsIn (errors : List Error) (after : Nat) (p : Recovery.Part Word) :
    List (Nat × List Text) :=
  let us := p.tokens.map (·.val.seen)
  let first := (us.head?.map (·.line)).getD after
  let last := (us.getLast?.map (·.line)).getD after
  if errors.any fun e => first ≤ e.line && e.line ≤ last then [(min after first, [])]
  else
    -- A part parses alone as a file, which ends at the part's last token.
    let us := (us.reverse.dropWhile (·.tok = .punct .semi)).reverse
    let stop := us.getLast?.map fun u => { u with class_ := .endOfFile, docs := [] }
    match parseTokens .file (us ++ stop.toList) with
    | .tree f => (rowsOf [.item] f).flatMap fun k =>
        startsOf after k ++ startsOfAll (braceLine k + 1) (membersOf k)
    | .error _ => []

/-- The starts in the parts of a file. -/
def startsFrom (errors : List Error) : (after : Nat) → List (Recovery.Part Word) →
    List (Nat × List Text)
  | _, [] => []
  | after, p :: ps =>
    startsIn errors after p
      ++ startsFrom errors (((p.tokens.getLast?.map (·.line)).getD after) + 1) ps

/-- The lines on which the declarations of a file start (errors.order), the first line of the file
among them. -/
def starts (cs : Text) : List (Nat × List Text) :=
  (1, []) :: startsFrom (fileErrors cs) 1 ((textReader cs).read 1)

/-- The line on which the declaration of a position starts. -/
def startOf (cs : Text) (pos : Nat) : Nat :=
  let line := (cs.take pos).count '\n' + 1
  (((starts cs).map (·.1)).filter (· ≤ line)).foldl max 1

/-- The text of the declaration that starts on a line, up to the next one. -/
def textOf (cs : Text) (start : Nat) : Text :=
  let next := ((starts cs).map (·.1)).filter (start < ·)
  match next with
  | [] => fromLine cs start
  | n :: ns => (fromLine cs start).take (lineStart cs (ns.foldl min n) - lineStart cs start)

/-- The files of a program, by the bytes of their paths. -/
abbrev Files := List (List UInt8 × Text)

def Files.text (fs : Files) (file : List UInt8) : Text :=
  ((fs.find? (·.1 = file)).map (·.2)).getD []

/-- A list, cut between the neighbours that aren't alike. -/
def runs {α : Type} (alike : α → α → Bool) : List α → List (List α)
  | [] => []
  | a :: as =>
    match runs alike as with
    | (b :: bs) :: rs => if alike a b then (a :: b :: bs) :: rs else [a] :: (b :: bs) :: rs
    | rs => [a] :: rs

theorem runs_flatten {α : Type} (alike : α → α → Bool) (l : List α) :
    (runs alike l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    unfold runs
    split
    · rename_i h
      rw [h] at ih
      split <;> simpa using ih
    · simpa using ih

/-- The diagnostics of a program's files, cut into declarations: those next to each other that lie
in lines of one declaration of one file. -/
def declarations (fs : Files) (found : List Observed) : List Declared :=
  let start (o : Observed) := startOf (fs.text o.place.file) o.place.pos
  (runs (fun a b => a.place.file = b.place.file && start a = start b) found).map fun ds =>
    match ds with
    | [] => ⟨[], [], []⟩
    | o :: _ =>
      let cs := fs.text o.place.file
      { names := ((starts cs).filter (·.1 = start o)).flatMap (·.2)
        words := wordsIn [] (textOf cs (start o))
        found := ds }

/-- The declarations of a program's diagnostics, sorted. -/
def declared (fs : Files) (found : List Observed) : List Declared :=
  declarations fs (found.mergeSort Observed.le)

theorem declared_found (fs : Files) (found : List Observed) :
    (declared fs found).flatMap (·.found) = found.mergeSort Observed.le := by
  have : ∀ l : List (List Observed), (l.map fun ds => (match ds with
      | [] => ⟨[], [], []⟩
      | o :: _ =>
        let cs := fs.text o.place.file
        { names := ((starts cs).filter (·.1 = startOf (fs.text o.place.file) o.place.pos)).flatMap
            (·.2)
          words := wordsIn [] (textOf cs (startOf (fs.text o.place.file) o.place.pos))
          found := ds } : Declared)).flatMap (·.found) = l.flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons ds l ih => cases ds <;> simp_all
  exact (this _).trans (runs_flatten _ _)

/-- **Where no declaration names a later one, the diagnostics are listed by file, position and
code** (errors.order), after those of the manifests. -/
theorem listing_plain {fs : Files} {ms found : List Observed}
    (h : ∀ i, ∀ j ∈ namesOf (declared fs found) i, j ≤ i) :
    listing ms (declared fs found) = ms.mergeSort Observed.le ++ found.mergeSort Observed.le := by
  rw [listing, causesFirst_plain h, flatMap_range, declared_found]

end Stilt.Grammar.Reports
