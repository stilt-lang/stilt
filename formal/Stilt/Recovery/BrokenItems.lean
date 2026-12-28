import Stilt.Recovery.Edits

/-!
# A declaration that doesn't parse, and its edit

A declaration with a syntax error has an address too (edits.files-with-syntax-errors). Its part runs
to the end of the text that was read with it, without the blank lines and the comments that end it:
these belong to what follows. `endOf` finds that end in one pass over the lines. This module proves:

- `endOf_spec`: the part ends with its last line that holds something else, whatever that line
  holds, and leaves out blank lines and comments only;
- `replaced_whole`: by its address and the hash of its text as it is written, it is replaced as a
  whole, and every character around it stays, the comments after it among them;
- `no_body`: it has no `/body` to edit.
-/

namespace Stilt.Recovery.Edits

/-- A character that separates words. -/
def isBlank (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r' || c = '\n'

/-- Whether a line is blank or only a comment. A `///` is a doc comment, which begins a part. -/
def skips (l : List Char) : Bool :=
  match l.dropWhile isBlank with
  | [] => true
  | '/' :: '/' :: '/' :: _ => false
  | '/' :: '/' :: _ => true
  | _ => false

/-- A line without the blanks that end it, its newline among them. -/
def trimEnd (l : List Char) : List Char := (l.reverse.dropWhile isBlank).reverse

/-- One pass over the lines that are left, `at_` characters into the text, with the end found so
far. -/
def endFrom (at_ end_ : Nat) : List (List Char) → Nat
  | [] => end_
  | l :: ls => endFrom (at_ + l.length) (if skips l then end_ else at_ + (trimEnd l).length) ls

/-- How many characters of a text, given by its lines, are its declaration's part. -/
def endOf (ls : List (List Char)) : Nat := endFrom 0 0 ls

theorem trimEnd_prefix (l : List Char) : ∃ r, l = trimEnd l ++ r ∧ ∀ c ∈ r, isBlank c = true := by
  refine ⟨(l.reverse.takeWhile isBlank).reverse, ?_, fun c hc => ?_⟩
  · rw [trimEnd, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · have := List.all_takeWhile (p := isBlank) (l := l.reverse)
    exact List.all_eq_true.1 this c (List.mem_reverse.1 hc)

theorem endFrom_spec : ∀ (ls : List (List Char)) (a e : Nat),
    ((∀ l ∈ ls, skips l) ∧ endFrom a e ls = e) ∨
      ∃ before l after, ls = before ++ l :: after ∧ skips l = false ∧ (∀ m ∈ after, skips m) ∧
        endFrom a e ls = a + before.flatten.length + (trimEnd l).length
  | [], _, _ => .inl ⟨nofun, rfl⟩
  | l :: ls, a, e => by
    simp only [endFrom]
    rcases endFrom_spec ls (a + l.length) (if skips l then e else a + (trimEnd l).length) with
      ⟨hs, he⟩ | ⟨before, m, after, rfl, hm, ha, he⟩
    · cases hl : skips l with
      | true =>
        refine .inl ⟨fun m hm => ?_, by rw [hl] at he; exact he⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hl
        · exact hs m hm
      | false => exact .inr ⟨[], l, ls, rfl, hl, hs, by rw [hl] at he; simpa using he⟩
    · exact .inr ⟨l :: before, m, after, rfl, hm, ha, by rw [he]; simp; omega⟩

/-- **A broken declaration ends with its last line that isn't blank or a comment**
(edits.files-with-syntax-errors): what is left out of its text is the blanks that end that line,
then blank lines and comments. That line may hold anything, so what follows a lexical error, which
gives no token, is in the part. -/
theorem endOf_spec {ls : List (List Char)} (h : ∃ l ∈ ls, skips l = false) :
    ∃ before l after blanks, ls = before ++ l :: after ∧ skips l = false ∧ (∀ m ∈ after, skips m) ∧
      l = trimEnd l ++ blanks ∧ (∀ c ∈ blanks, isBlank c) ∧
      ls.flatten.take (endOf ls) = before.flatten ++ trimEnd l ∧
      ls.flatten.drop (endOf ls) = blanks ++ after.flatten := by
  rcases endFrom_spec ls 0 0 with ⟨hs, _⟩ | ⟨before, l, after, rfl, hl, ha, he⟩
  · obtain ⟨l, hm, hl⟩ := h
    rw [hs l hm] at hl
    cases hl
  · obtain ⟨blanks, hb, hblank⟩ := trimEnd_prefix l
    have hlen : endOf (before ++ l :: after) = (before.flatten ++ trimEnd l).length := by
      rw [endOf, he]; simp
    have hflat : (before ++ l :: after).flatten =
        (before.flatten ++ trimEnd l) ++ (blanks ++ after.flatten) := by
      conv => lhs; rw [hb]
      simp [List.append_assoc]
    refine ⟨before, l, after, blanks, rfl, hl, ha, hb, hblank, ?_, ?_⟩
    · rw [hlen, hflat, List.take_left']; rfl
    · rw [hlen, hflat, List.drop_left']; rfl

/-! ## Its part -/

/-- The declaration of path `a` in a text that doesn't parse, as nodes of its file: its part, and
what the part leaves out. The part holds text alone: no body, and no member. -/
def broken (a : List Seg) (ls : List (List Char)) : List Node :=
  [.group (some (a, false)) [.text (ls.flatten.take (endOf ls))],
    .text (ls.flatten.drop (endOf ls))]

/-- Cutting the part from its text loses nothing. -/
theorem broken_source (a : List Seg) (ls : List (List Char)) :
    sources (broken a ls) = ls.flatten := by
  simp [broken, sources, Node.source]

theorem hits_none {b : Addr} : ∀ {ns : List Node} (i : Nat), (∀ n ∈ ns, n.hits b = []) →
    (addrsFrom i ns).filter (fun x => x.2 = b) = []
  | [], _, _ => rfl
  | n :: ns, i, h => by
    have h1 := h n List.mem_cons_self
    simp only [Node.hits, List.map_eq_nil_iff] at h1
    rw [addrsFrom, List.filter_append,
      hits_none (i + 1) fun m hm => h m (List.mem_cons_of_mem _ hm), List.append_nil,
      List.filter_map]
    simpa [Function.comp_def] using h1

/-- The parts that an address names in a file with a broken declaration, when nothing else has its
path. -/
theorem hits_broken {a : List Seg} {ls : List (List Char)} {xs ys : List Node} {b : Bool}
    (h : ∀ n ∈ xs ++ ys, n.hits (a, b) = []) :
    (Node.group none (xs ++ broken a ls ++ ys)).hits (a, b) = if b then [] else [[xs.length]] := by
  have hx := hits_none (b := (a, b)) 0 fun n hn => h n (List.mem_append_left _ hn)
  have hy := hits_none (b := (a, b)) (xs.length + 2) fun n hn => h n (List.mem_append_right _ hn)
  simp only [Node.hits, Node.addrs, Option.toList_none, List.map_nil, List.nil_append,
    addrsFrom_append, List.filter_append, hx, List.length_append, Nat.zero_add]
  rw [show (broken a ls).length = 2 from rfl, hy]
  cases b <;> simp [broken, addrsFrom, Node.addrs]

/-- **A broken declaration has no body to edit** (edits.files-with-syntax-errors): its `/body` is
refused with E0701. -/
theorem no_body {H : Hashing} {a : List Seg} {ls : List (List Char)} {xs ys : List Node}
    (h : ∀ n ∈ xs ++ ys, n.hits (a, true) = []) (d : BitVec 16) :
    resolve H (.group none (xs ++ broken a ls ++ ys)) (a, true) d = .error .noPart :=
  (refusals_are_exact H _ _ d).1.2 (by rw [hits_broken h]; rfl)

theorem modify_middle {α : Type} (f : α → α) (x : α) (ys : List α) : ∀ xs : List α,
    (xs ++ x :: ys).modify xs.length f = xs ++ f x :: ys
  | [] => rfl
  | y :: xs => congrArg (y :: ·) (modify_middle f x ys xs)

/-- **A declaration that doesn't parse is replaced as a whole, by its address**
(edits.files-with-syntax-errors). `canon` gives its text exactly as it is written, whose hash the
edit has. The new text takes its place, and every other character of the file stays: the blank
lines and the comments that follow it too.

Missing from edits.files-with-syntax-errors: how a part's text gives the path of its declaration,
which the parser reads. -/
theorem replaced_whole {H : Hashing} (written : ∀ a s, H.canon (.group a [.text s]) = s)
    {a : List Seg} {ls : List (List Char)} {xs ys : List Node}
    (h : ∀ n ∈ xs ++ ys, n.hits (a, false) = []) (m : Node) :
    ∃ n', applyAll H (.group none (xs ++ broken a ls ++ ys))
        [⟨(a, false), H.hash (ls.flatten.take (endOf ls)), some m⟩] = some n' ∧
      n'.source = sources xs ++ m.source ++ ls.flatten.drop (endOf ls) ++ sources ys := by
  have hat : (Node.group none (xs ++ broken a ls ++ ys)).at [xs.length] =
      some (.group (some (a, false)) [.text (ls.flatten.take (endOf ls))]) := by
    simp [Node.at, broken]
  have hr : resolve H (.group none (xs ++ broken a ls ++ ys)) (a, false)
      (H.hash (ls.flatten.take (endOf ls))) = .ok [xs.length] := by
    refine ((refusals_are_exact H _ _ _).2.2.2 _).2 ?_
    rw [Node.matching, hits_broken h]
    refine List.filter_eq_self.2 fun p hp => ?_
    rw [List.mem_singleton.1 hp, hat]
    simp [Hashing.of, written]
  have ht : Edit.target H (.group none (xs ++ broken a ls ++ ys))
      ⟨(a, false), H.hash (ls.flatten.take (endOf ls)), some m⟩ = .ok ([xs.length], m) := by
    unfold Edit.target
    rw [hr]
  have ha : Accepted H (.group none (xs ++ broken a ls ++ ys))
      [⟨(a, false), H.hash (ls.flatten.take (endOf ls)), some m⟩] := by
    refine ⟨fun e he => ?_, ?_⟩
    · rw [List.mem_singleton.1 he]
      exact ⟨_, ht⟩
    · simp only [targets, List.filterMap_cons, ht, Except.toOption, List.filterMap_nil]
      exact List.pairwise_singleton _ _
  refine ⟨_, ite_eq_left ha, ?_⟩
  simp only [targets, List.filterMap_cons, ht, Except.toOption, List.filterMap_nil, putAll,
    List.foldl_cons, List.foldl_nil, Node.put, Node.source]
  rw [List.append_assoc]
  simp only [broken, List.cons_append, List.nil_append, modify_middle, sources_append, sources,
    Node.source, List.append_assoc]

/-! ## Examples -/

/-- A `}` left out, a string that its line leaves open, a comment and a blank line: the part ends
with the string, and the comment stays in the file. -/
example :
    let ls := ["fn f() {\n", "  \"open\n", "\n", "// About g.\n", "\n"].map String.toList
    ls.flatten.take (endOf ls) = "fn f() {\n  \"open".toList ∧
      ls.flatten.drop (endOf ls) = "\n\n// About g.\n\n".toList := by decide +kernel

/-- A doc comment isn't left out: with nothing declared after it, it is the part's own. -/
example : skips "  // note\n".toList = true ∧ skips "\t\n".toList = true ∧
    skips "/// A doc.\n".toList = false ∧ skips "x // note\n".toList = false := by decide +kernel

end Stilt.Recovery.Edits
