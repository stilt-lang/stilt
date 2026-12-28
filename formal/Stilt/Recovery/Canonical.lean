/-!
# Canonical text is a normal form

A formatter prints the tree that a text has. `Layout` states what the Reference asks of `stilt fmt`
(syntax.format): printed at any indentation, a tree is read back as itself. From that alone,

- `format_twice`: formatting a formatted text changes nothing;
- `canonical_iff`: two texts have one canonical text exactly when they have one tree, so a hash
  covers the tree and the comments, and nothing of the source's lines or indentation;
- `canonical_print`: a part printed at any indentation has the canonical text that it had, so
  formatting a file, reindenting it or moving a method into another block changes no hash.

`blocks` is a layout for a language of lines and nested blocks, for which the assumption is
proved. That Stilt's own formatter meets it is not proved here: it is what `just formatter`
checks.
-/

namespace Stilt.Recovery.Canonical

/-- A language's trees, the comments among them, with how a formatter prints one at an indentation
and how a text is read. -/
structure Layout where
  Tree : Type
  print : Nat → Tree → List Char
  read : List Char → Option Tree
  read_print : ∀ d t, read (print d t) = some t

variable (L : Layout)

/-- **The canonical text** of a part's source text (edits.canonical-text): what the formatter prints
for its tree at the outermost indentation, when it has one.

Missing from edits.canonical-text: that `stilt fmt` meets what a layout asks. `just formatter`
checks it. -/
def Layout.canonical (s : List Char) : Option (List Char) := (L.read s).map (L.print 0)

/-- **The canonical text is a normal form**: formatting twice changes nothing. -/
theorem Layout.format_twice {s c : List Char} (h : L.canonical s = some c) :
    L.canonical c = some c := by
  obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.1 h
  simp [canonical, L.read_print]

/-- **A canonical text covers the tree and nothing else** (edits.canonical-text). -/
theorem Layout.canonical_iff {s s' : List Char} {t t' : L.Tree} (h : L.read s = some t)
    (h' : L.read s' = some t') : L.canonical s = L.canonical s' ↔ t = t' := by
  simp only [canonical, h, h', Option.map_some, Option.some.injEq]
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  have := L.read_print 0 t
  rw [he, L.read_print] at this
  exact (Option.some.inj this).symm

/-- **A part keeps its canonical text, and so its hash, wherever it is printed**
(edits.canonical-text, edits.hash): formatted in its place, moved into another block or
reindented. -/
theorem Layout.canonical_print {s : List Char} {t : L.Tree} (h : L.read s = some t) (d : Nat) :
    L.canonical (L.print d t) = L.canonical s := by
  simp [canonical, L.read_print, h]

/-- An edit's text, printed at the part's indentation (edits.writing), has the hash that the text
has alone: so the hash that a command reports for a part is the one that its text promised. -/
theorem Layout.edit_hash {hash : List Char → BitVec 16} {s c : List Char} (h : L.canonical s = some c)
    (d : Nat) : ∃ t, L.read s = some t ∧ (L.canonical (L.print d t)).map hash = some (hash c) := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨t, ht, by simp [canonical, L.read_print]⟩

/-! ## A language of lines and blocks -/

/-- A line of words, or a block with the words before its brace. A comment is a line of its own. -/
inductive Item where
  | line (w : List Char) (ws : List (List Char))
  | block (head : List (List Char)) (inside : List Item)

/-- A word: it isn't empty and holds no space, line break or brace. -/
def word (w : List Char) : Bool := !w.isEmpty && w.all fun c => c != ' ' && c != '\n' && c != '{' && c != '}'

mutual

def Item.fine : Item → Bool
  | .line w ws => word w && ws.all word
  | .block head inside => head.all word && allFine inside

def allFine : List Item → Bool
  | [] => true
  | i :: is => i.fine && allFine is

end

mutual

/-- The lines of an item, each with its indentation. -/
def Item.lines (d : Nat) : Item → List (Nat × List (List Char))
  | .line w ws => [(d, w :: ws)]
  | .block head inside => (d, head ++ [['{']]) :: allLines (d + 1) inside ++ [(d, [['}']])]

def allLines (d : Nat) : List Item → List (Nat × List (List Char))
  | [] => []
  | i :: is => i.lines d ++ allLines d is

end

/-- A line's text: two spaces for each level, and the words, each followed by a space or the line's
end. -/
def lineText : Nat × List (List Char) → List Char
  | (d, ws) => List.replicate (2 * d) ' ' ++ (ws.flatMap (· ++ [' '])) ++ ['\n']

def printItems (d : Nat) (is : List Item) : List Char := (allLines d is).flatMap lineText

/-- Reads the words of a text, with those of each line apart. `w` is the word begun, and `ws` the
line's words before it. -/
def readLines (w : List Char) (ws : List (List Char)) : List Char → List (List (List Char))
  | [] => if w.isEmpty && ws.isEmpty then [] else [if w.isEmpty then ws else ws ++ [w]]
  | c :: s =>
    if c = '\n' then (if w.isEmpty then ws else ws ++ [w]) :: readLines [] [] s
    else if c = ' ' then readLines [] (if w.isEmpty then ws else ws ++ [w]) s
    else readLines (w ++ [c]) ws s

/-- Reads lines as items: what is read of the block that a line is in, and the blocks around it.
An empty line is skipped. -/
def readItems (now : List Item) (around : List (List (List Char) × List Item)) :
    List (List (List Char)) → Option (List Item)
  | [] => if around.isEmpty then some now else none
  | l :: ls =>
    if l = [['}']] then
      match around with
      | [] => none
      | (head, before) :: around => readItems (before ++ [.block head now]) around ls
    else if l.getLast? = some ['{'] then readItems [] ((l.dropLast, now) :: around) ls
    else match l with
      | [] => readItems now around ls
      | w :: ws => readItems (now ++ [.line w ws]) around ls

/-! ## Reading what is printed -/

theorem readLines_word {w' s : List Char} (hw : ∀ c ∈ w', c ≠ ' ' ∧ c ≠ '\n') (w : List Char)
    (ws : List (List Char)) : readLines w ws (w' ++ s) = readLines (w ++ w') ws s := by
  induction w' generalizing w with
  | nil => simp
  | cons c w' ih =>
    have := hw c List.mem_cons_self
    rw [List.cons_append, readLines, ite_eq_right this.2, ite_eq_right this.1,
      ih fun d hd => hw d (List.mem_cons_of_mem _ hd)]
    simp

/-- A word of a line, a brace among them. -/
def Plain (w : List Char) : Prop := w ≠ [] ∧ ∀ c ∈ w, c ≠ ' ' ∧ c ≠ '\n'

theorem readLines_words : ∀ {ws' : List (List Char)} {s : List Char}, (∀ w ∈ ws', Plain w) →
    ∀ ws, readLines [] ws (ws'.flatMap (· ++ [' ']) ++ s) = readLines [] (ws ++ ws') s
  | [], _, _, ws => by simp
  | w :: ws', s, h, ws => by
    have hw := h w List.mem_cons_self
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc, readLines_word hw.2, List.nil_append,
      List.singleton_append, readLines, ite_eq_right (by decide), ite_eq_left rfl]
    have hne : w.isEmpty = false := by cases w <;> simp_all [Plain]
    rw [hne, ite_eq_right (by decide), readLines_words fun v hv => h v (List.mem_cons_of_mem _ hv)]
    simp

theorem readLines_spaces {s : List Char} {ws : List (List Char)} : ∀ n,
    readLines [] ws (List.replicate n ' ' ++ s) = readLines [] ws s
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append, readLines, ite_eq_right (by decide), ite_eq_left rfl]
    exact readLines_spaces n

theorem readLines_line {l : Nat × List (List Char)} {s : List Char} (h : ∀ w ∈ l.2, Plain w) :
    readLines [] [] (lineText l ++ s) = l.2 :: readLines [] [] s := by
  obtain ⟨d, ws⟩ := l
  simp only [lineText, List.append_assoc]
  rw [readLines_spaces, readLines_words h, List.singleton_append, readLines, ite_eq_left rfl]
  simp

theorem readLines_all : ∀ {ls : List (Nat × List (List Char))}, (∀ l ∈ ls, ∀ w ∈ l.2, Plain w) →
    readLines [] [] (ls.flatMap lineText) = ls.map (·.2)
  | [], _ => rfl
  | l :: ls, h => by
    rw [List.flatMap_cons, readLines_line (h l List.mem_cons_self),
      readLines_all fun k hk => h k (List.mem_cons_of_mem _ hk)]
    rfl

theorem plain_of_word {w : List Char} (h : word w = true) : Plain w ∧ w ≠ ['{'] ∧ w ≠ ['}'] := by
  simp only [word, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  refine ⟨⟨h.1, fun c hc => ⟨(h.2 c hc).1.1.1, (h.2 c hc).1.1.2⟩⟩, ?_, ?_⟩
  · rintro rfl; exact (h.2 '{' List.mem_cons_self).1.2 rfl
  · rintro rfl; exact (h.2 '}' List.mem_cons_self).2 rfl

mutual

theorem lines_plain (d : Nat) : ∀ {i : Item}, i.fine = true → ∀ l ∈ i.lines d, ∀ w ∈ l.2, Plain w
  | .line v vs, h, l, hl, w, hw => by
    simp only [Item.fine, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Item.lines, List.mem_singleton] at hl
    subst hl
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (plain_of_word h.1).1
    · exact (plain_of_word (h.2 w hw)).1
  | .block head inside, h, l, hl, w, hw => by
    simp only [Item.fine, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Item.lines, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hl
    rcases hl with rfl | hl | rfl
    · rcases List.mem_append.1 hw with hw | hw
      · exact (plain_of_word (h.1 w hw)).1
      · rw [List.mem_singleton.1 hw]; exact ⟨by decide, by decide⟩
    · exact allLines_plain (d + 1) h.2 l hl w hw
    · rw [List.mem_singleton.1 hw]; exact ⟨by decide, by decide⟩

theorem allLines_plain (d : Nat) : ∀ {is : List Item}, allFine is = true →
    ∀ l ∈ allLines d is, ∀ w ∈ l.2, Plain w
  | [], _, l, hl, _, _ => absurd hl List.not_mem_nil
  | i :: is, h, l, hl, w, hw => by
    simp only [allFine, Bool.and_eq_true] at h
    rcases List.mem_append.1 hl with hl | hl
    · exact lines_plain d h.1 l hl w hw
    · exact allLines_plain d h.2 l hl w hw

end

mutual

theorem readItems_item (d : Nat) : ∀ {i : Item}, i.fine = true → ∀ now around rest,
    readItems now around ((i.lines d).map (·.2) ++ rest) = readItems (now ++ [i]) around rest
  | .line v vs, h, now, around, rest => by
    simp only [Item.fine, Bool.and_eq_true, List.all_eq_true] at h
    have h1 : v :: vs ≠ [['}']] := fun he => (plain_of_word h.1).2.2 (List.cons.inj he).1
    have h2 : (v :: vs).getLast? ≠ some ['{'] := by
      intro he
      have hm := List.mem_of_getLast? he
      rcases List.mem_cons.1 hm with rfl | hm
      · exact (plain_of_word h.1).2.1 rfl
      · exact (plain_of_word (h.2 _ hm)).2.1 rfl
    simp only [Item.lines, List.map_cons, List.map_nil, List.singleton_append]
    rw [readItems.eq_def]
    simp only [h1, h2, ite_false]
  | .block head inside, h, now, around, rest => by
    simp only [Item.fine, Bool.and_eq_true, List.all_eq_true] at h
    have h1 : head ++ [['{']] ≠ [['}']] := by
      intro he
      have := congrArg List.getLast? he
      simp at this
    simp only [Item.lines, List.map_cons, List.map_append, List.map_nil, List.cons_append,
      List.append_assoc, List.nil_append]
    rw [readItems.eq_def]
    simp only [h1, ite_false, List.getLast?_concat, ite_true, List.dropLast_concat]
    rw [readItems_all (d + 1) h.2, List.nil_append, readItems.eq_def]
    simp only [ite_true]

theorem readItems_all (d : Nat) : ∀ {is : List Item}, allFine is = true → ∀ now around rest,
    readItems now around ((allLines d is).map (·.2) ++ rest) = readItems (now ++ is) around rest
  | [], _, now, around, rest => by simp [allLines]
  | i :: is, h, now, around, rest => by
    simp only [allFine, Bool.and_eq_true] at h
    simp only [allLines, List.map_append, List.append_assoc]
    rw [readItems_item d h.1, readItems_all d h.2, List.append_assoc]
    rfl

end

/-- A layout of the language of lines and blocks, for which what `Layout` assumes is proved. -/
def blocks : Layout where
  Tree := { is : List Item // allFine is = true }
  print d t := printItems d t.1
  read s := (readItems [] [] (readLines [] [] s)).bind fun is =>
    if h : allFine is = true then some ⟨is, h⟩ else none
  read_print d t := by
    obtain ⟨is, h⟩ := t
    have h1 := readItems_all d h [] [] []
    rw [List.append_nil] at h1
    rw [printItems, readLines_all (allLines_plain d h), h1]
    simp [readItems, h]

/-- Two texts of one tree have one canonical text, and one more word gives another. -/
example : blocks.canonical "fn  f {\n x\n\n   y }\n}".toList = none ∧
    blocks.canonical "fn  f {\n x\n\n}".toList = blocks.canonical "  fn f {\n        x\n  }\n".toList ∧
    blocks.canonical "fn f {\n x\n}".toList ≠ blocks.canonical "fn f {\n x y\n}".toList := by
  decide +kernel

end Stilt.Recovery.Canonical
