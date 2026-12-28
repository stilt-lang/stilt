import Stilt.Staging.Tokens

/-!
# A cursor reads tokens in order, and reports what it finds

`meta.cursor(ts)` reads the tokens of a part one after another (macros.cursor). `Method` is the
table of its methods, `Method.run` what each reads, and `Reading` a macro's code that calls them,
each call free to depend on what the calls before it gave.

* `reading_in_order`: what a reading takes is a run of the tokens from where the cursor stands, so
  no token is skipped, read twice or read out of order.
* `reading_error`: an error that a reading raises is at a token of the part, at any depth, or at
  what closes the part or a group of it. So it is in the user's source (macros.raised-errors).
* `one_error`: a method that reads one token fails at that token, or at the close when none is left.
* `form_only`: the expression, pattern or type that a method reads is the only one that starts at the
  cursor and stops before a `,`, a `;` or the end. "The longest" chooses nothing.

What the language's parser accepts is a parameter, `Parser`, as in `Stilt.Staging.Tokens`, whose
second property it shares.
-/

namespace Stilt.Staging.Cursor

/-- A token with its place, as `Token.kind` and `Token.span` give them. A
group holds its tokens and the place of what closes it. -/
inductive CTok where
  | word (text : String) (span : Nat)
  | number (text : String) (span : Nat)
  | text (value : String) (span : Nat)
  | interpolated (span : Nat)
  | punct (mark : String) (span : Nat)
  | group (delim : Delim) (items : List CTok) (close span : Nat)

def CTok.span : CTok → Nat
  | .word _ p | .number _ p | .text _ p | .interpolated p | .punct _ p | .group _ _ _ p => p

mutual

/-- The places of a token: its own, and those of what a group holds and is closed by. -/
def CTok.places : CTok → List Nat
  | .group _ ts c p => p :: c :: placesAll ts
  | .word _ p | .number _ p | .text _ p | .interpolated p | .punct _ p => [p]

def placesAll : List CTok → List Nat
  | [] => []
  | t :: ts => t.places ++ placesAll ts

end

/-- Whether tokens stop a form: none are left, or the next is a `,` or a `;` (macros.cursor). -/
def stops : List CTok → Bool
  | [] => true
  | .punct m _ :: _ => m == "," || m == ";"
  | _ => false

/-- The forms that a cursor parses. -/
inductive Form | expr | pattern | type
  deriving DecidableEq

/-- What the language's parser accepts, as far as a cursor needs it. -/
structure Parser where
  keyword : String → Bool
  form : Form → List CTok → Bool
  /-- How many tokens it reads before the one that fits no form. -/
  reads : Form → List CTok → Nat
  nonempty : ∀ k, form k [] = false
  /-- No form goes on past a `,` or a `;` that stands right after a shorter form of its kind. -/
  ends : ∀ k a b, form k a = true → form k (a ++ b) = true → b ≠ [] → stops b = false

/-- What a read gives, with the tokens left, or the place of the error that it raises. -/
abbrev Result (α : Type) := Except Nat (α × List CTok)

/-- The place of the next token, or the close when none is left (macros.cursor). -/
def found (close : Nat) : List CTok → Nat
  | [] => close
  | t :: _ => t.span

/-- Reads the next token when `p` gives something for it. -/
def take {α : Type} (p : CTok → Option α) (close : Nat) : List CTok → Result α
  | [] => .error close
  | t :: ts => match p t with
    | some a => .ok (a, ts)
    | none => .error t.span

/-- Reads the next token when `p` holds of it, and says whether it did. -/
def takeIf (p : CTok → Bool) : List CTok → Bool × List CTok
  | [] => (false, [])
  | t :: ts => if p t then (true, ts) else (false, t :: ts)

/-- Whether a token is the word `w`, its ASCII letters compared without case. -/
def isWord (w : String) : CTok → Bool
  | .word x _ => x.toList.map Char.toLower == w.toList.map Char.toLower
  | _ => false

def isPunct (m : String) : CTok → Bool
  | .punct x _ => x == m
  | _ => false

variable (G : Parser)

/-- The token as a name: an identifier, never a keyword. -/
def asName : CTok → Option String
  | .word x _ => if G.keyword x then none else some x
  | _ => none

/-- One name or more with the mark `sep` between them. -/
def namesBy (sep : String) (close : Nat) : List CTok → Result (List String)
  | [] => .error close
  | [t] => match asName G t with
    | some n => .ok ([n], [])
    | none => .error t.span
  | t :: s :: ts => match asName G t with
    | none => .error t.span
    | some n => if isPunct sep s then (namesBy sep close ts).map fun r => (n :: r.1, r.2)
      else .ok ([n], s :: ts)

/-- The longest run of the next tokens that is a form and that a `,`, a `;` or the end follows. -/
def longest (k : Form) (ts : List CTok) : Option Nat :=
  (List.range (ts.length + 1)).reverse.find? fun n => G.form k (ts.take n) && stops (ts.drop n)

/-- Reads a form, or fails at the token where the parser stops. -/
def readForm (k : Form) (close : Nat) (ts : List CTok) : Result (List CTok) :=
  match longest G k ts with
  | some n => .ok (ts.take n, ts.drop n)
  | none => .error (found close (ts.drop (G.reads k ts)))

/-- The methods of a cursor that read, with what each gives (macros.cursor). `peek` and `at_end` read
nothing. -/
inductive Method : Type → Type
  | peek : Method (Option CTok)
  | next : Method CTok
  | atEnd : Method Bool
  | «end» : Method Unit
  | word (w : String) : Method Nat
  | wordIf (w : String) : Method Bool
  | punct (m : String) : Method Nat
  | punctIf (m : String) : Method Bool
  | punctOf (ms : List String) : Method String
  | name : Method String
  | namesBy (sep : String) : Method (List String)
  | text : Method String
  | number : Method CTok
  | group (d : Delim) : Method (List CTok × Nat)
  | form (k : Form) : Method (List CTok)
  | bracedExpr : Method (List CTok)

def asGroup (d : Delim) : CTok → Option (List CTok × Nat)
  | .group e ts c _ => if e = d then some (ts, c) else none
  | _ => none

/-- What a method reads from the tokens `ts`, which `close` ends. -/
def Method.run {α : Type} (close : Nat) (ts : List CTok) : Method α → Result α
  | .peek => .ok (ts.head?, ts)
  | .next => take some close ts
  | .atEnd => .ok (ts.isEmpty, ts)
  | .end => if ts.isEmpty then .ok ((), ts) else .error (found close ts)
  | .word w => take (fun t => if isWord w t then some t.span else none) close ts
  | .wordIf w => .ok (takeIf (isWord w) ts)
  | .punct m => take (fun t => if isPunct m t then some t.span else none) close ts
  | .punctIf m => .ok (takeIf (isPunct m) ts)
  | .punctOf ms => take (fun t => ms.find? (isPunct · t)) close ts
  | .name => take (asName G) close ts
  | .namesBy sep => Cursor.namesBy G sep close ts
  | .text => take (fun | .text v _ => some v | _ => none) close ts
  | .number => take (fun | .number x p => some (.number x p) | _ => none) close ts
  | .group d => take (asGroup d) close ts
  | .form k => readForm G k close ts
  | .bracedExpr => match take (asGroup .brace) close ts with
    | .error e => .error e
    | .ok ((inner, c), rest) => match readForm G .expr c inner with
      | .error e => .error e
      | .ok (e, []) => .ok (e, rest)
      | .ok (_, t :: _) => .error t.span

/-- The code of a macro that reads a part: a result, or a method and what follows from what it
gave. -/
inductive Reading (α : Type) : Type 1
  | done (a : α)
  | call {β : Type} (m : Method β) (rest : β → Reading α)

def Reading.run {α : Type} (close : Nat) : Reading α → List CTok → Result α
  | .done a, ts => .ok (a, ts)
  | .call m rest, ts => match m.run G close ts with
    | .ok (b, ts') => (rest b).run close ts'
    | .error e => .error e

/-! ## What a method reads -/

variable {G}

/-- A read is good: it takes a run of the next tokens, and fails at a place of theirs or at the
close. -/
def Good {α : Type} (close : Nat) (ts : List CTok) : Result α → Prop
  | .ok (_, rest) => ∃ used, ts = used ++ rest
  | .error e => e = close ∨ e ∈ placesAll ts

theorem span_mem (t : CTok) : t.span ∈ t.places := by cases t <;> simp [CTok.span, CTok.places]

theorem placesAll_append : ∀ a b : List CTok, placesAll (a ++ b) = placesAll a ++ placesAll b
  | [], _ => rfl
  | t :: a, b => by simp [placesAll, placesAll_append a b]

theorem found_place (close : Nat) (used rest : List CTok) :
    found close rest = close ∨ found close rest ∈ placesAll (used ++ rest) := by
  cases rest with
  | nil => exact .inl rfl
  | cons t rest =>
    rw [placesAll_append]
    exact .inr (List.mem_append_right _ (List.mem_append_left _ (span_mem t)))

theorem take_good {α : Type} (p : CTok → Option α) (close : Nat) (ts : List CTok) :
    Good close ts (take p close ts) := by
  cases ts with
  | nil => exact .inl rfl
  | cons t ts =>
    simp only [take]
    cases p t with
    | some a => exact ⟨[t], rfl⟩
    | none => exact found_place close [] (t :: ts)

theorem takeIf_good (p : CTok → Bool) (close : Nat) (ts : List CTok) :
    Good close ts (.ok (takeIf p ts) : Result Bool) := by
  cases ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts =>
    simp only [takeIf]
    by_cases h : p t = true
    · rw [ite_eq_left h]; exact ⟨[t], rfl⟩
    · rw [ite_eq_right h]; exact ⟨[], rfl⟩

theorem namesBy_good (sep : String) (close : Nat) : ∀ ts, Good close ts (namesBy G sep close ts)
  | [] => .inl rfl
  | [t] => by
    unfold namesBy
    split
    · exact ⟨[t], rfl⟩
    · exact found_place close [] [t]
  | t :: s :: ts => by
    unfold namesBy
    split
    · exact found_place close [] (t :: s :: ts)
    · split
      · have ih := namesBy_good sep close ts
        cases hr : namesBy G sep close ts with
        | ok r =>
          rw [hr] at ih
          obtain ⟨used, hu⟩ := ih
          exact ⟨t :: s :: used, by simp [hu]⟩
        | error e =>
          rw [hr] at ih
          refine ih.imp id fun h => ?_
          exact List.mem_append_right _ (List.mem_append_right _ h)
      · exact ⟨[t], rfl⟩

theorem readForm_good (k : Form) (close : Nat) (ts : List CTok) : Good close ts (readForm G k close ts) := by
  unfold readForm
  split
  · exact ⟨_, (List.take_append_drop _ ts).symm⟩
  · have := found_place close (ts.take (G.reads k ts)) (ts.drop (G.reads k ts))
    rwa [List.take_append_drop] at this

theorem method_good {α : Type} (close : Nat) (ts : List CTok) (m : Method α) :
    Good close ts (m.run G close ts) := by
  cases m with
  | peek | atEnd => exact ⟨[], rfl⟩
  | next => exact take_good some close ts
  | word | punct | punctOf | name | text | number | group => exact take_good _ close ts
  | wordIf | punctIf => exact takeIf_good _ close ts
  | «end» =>
    unfold Method.run
    split
    · exact ⟨[], rfl⟩
    · exact found_place close [] ts
  | namesBy sep => exact namesBy_good sep close ts
  | form k => exact readForm_good k close ts
  | bracedExpr =>
    unfold Method.run
    have ht := take_good (asGroup .brace) close ts
    cases h : take (asGroup .brace) close ts with
    | error e => rw [h] at ht; exact ht
    | ok r =>
      obtain ⟨⟨inner, c⟩, rest⟩ := r
      -- The group is the first token, whose places hold those of its contents and of its close.
      have hin : ∀ e, e = c ∨ e ∈ placesAll inner → e = close ∨ e ∈ placesAll ts := by
        intro e he
        cases ts with
        | nil => cases h
        | cons t ts =>
          cases t with
          | group d items c' p =>
            simp only [take, asGroup] at h
            by_cases hd : d = .brace
            · rw [ite_eq_left hd] at h
              cases h
              refine .inr (List.mem_append_left _ ?_)
              simp only [CTok.places, List.mem_cons]
              exact .inr he
            · rw [ite_eq_right hd] at h; cases h
          | _ => cases h
      have hf := readForm_good (G := G) .expr c inner
      dsimp only
      cases hr : readForm G .expr c inner with
      | error e => rw [hr] at hf; exact hin e hf
      | ok r =>
        obtain ⟨e, _ | ⟨t, left⟩⟩ := r
        · rw [h] at ht; exact ht
        · rw [hr] at hf
          obtain ⟨used, rfl⟩ := hf
          exact hin _ (found_place c used (t :: left))

theorem reading_good {α : Type} (close : Nat) (r : Reading α) : ∀ ts, Good close ts (r.run G close ts) := by
  induction r with
  | done a => exact fun ts => ⟨[], rfl⟩
  | call m rest ih =>
    intro ts
    have hm := method_good (G := G) close ts m
    unfold Reading.run
    cases h : m.run G close ts with
    | error e => rw [h] at hm; exact hm
    | ok r =>
      obtain ⟨b, ts'⟩ := r
      rw [h] at hm
      obtain ⟨used, rfl⟩ := hm
      have := ih b ts'
      dsimp only
      cases hr : (rest b).run G close ts' with
      | error e =>
        rw [hr] at this
        exact this.imp id fun h => by rw [placesAll_append]; exact List.mem_append_right _ h
      | ok r =>
        rw [hr] at this
        obtain ⟨used', hu⟩ := this
        exact ⟨used ++ used', by rw [List.append_assoc, ← hu]⟩

/-- **A reading takes the tokens in order** (macros.cursor): whatever methods a macro calls, what
they read is a run of the tokens from where the cursor stands, and the rest is left as it was. -/
theorem reading_in_order {α : Type} {close : Nat} {r : Reading α} {ts rest : List CTok} {a : α}
    (h : r.run G close ts = .ok (a, rest)) : ∃ used, ts = used ++ rest := by
  have := reading_good (G := G) close r ts
  rwa [h] at this

/-- **An error of a cursor is at a token that the user wrote** (macros.cursor, macros.raised-errors):
one of the part's, at any depth, or what closes the part or one of its groups.

Missing from macros.cursor: the words of the error's message, and that what a form's tokens name
resolves where the use is, which is macros.hygiene. -/
theorem reading_error {α : Type} {close e : Nat} {r : Reading α} {ts : List CTok}
    (h : r.run G close ts = .error e) : e = close ∨ e ∈ placesAll ts := by
  have := reading_good (G := G) close r ts
  rwa [h] at this

/-- **A method that reads one token fails at that token, or at the close when none is left**
(macros.cursor), and it fails exactly when the token isn't what it expects. -/
theorem one_error {α : Type} (p : CTok → Option α) (close e : Nat) (ts : List CTok) :
    take p close ts = .error e ↔ (ts.head?.bind p) = none ∧ e = found close ts := by
  cases ts with
  | nil => simp [take, found, eq_comm]
  | cons t ts =>
    simp only [take, found, List.head?_cons, Option.bind_some]
    cases p t <;> simp [eq_comm]

/-! ## The longest form is the only one -/

theorem stops_append (t : CTok) (a b : List CTok) : stops (t :: a ++ b) = stops (t :: a) := by
  cases t <;> rfl

theorem longest_spec {k : Form} {ts : List CTok} {n : Nat} (h : longest G k ts = some n) :
    G.form k (ts.take n) = true ∧ stops (ts.drop n) = true := by
  simpa using List.find?_some h

/-- **A cursor reads the one form that fits** (macros.cursor): a run of the next tokens that is a
form, and that a `,`, a `;` or the end follows, is what it reads. So it reads a form whenever there
is one, and no shorter one would do. -/
theorem form_only {k : Form} {a b : List CTok} (close : Nat) (ha : G.form k a = true) (hb : stops b = true) :
    readForm G k close (a ++ b) = .ok (a, b) := by
  have hs : (longest G k (a ++ b)).isSome = true := by
    unfold longest
    rw [List.find?_isSome]
    refine ⟨a.length, by simp; omega, by simp [ha, hb]⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨hf, hst⟩ := longest_spec hn
  have key : (a ++ b).take n = a ∧ (a ++ b).drop n = b := by
    refine List.append_inj ((List.take_append_drop n (a ++ b))) ?_
    -- One of the two is a prefix of the other, and a form doesn't go on past what stops it.
    rcases List.append_eq_append_iff.1 (List.take_append_drop n (a ++ b)) with ⟨c, h₁, h₂⟩ | ⟨c, h₁, h₂⟩
    · rcases c with _ | ⟨t, c⟩
      · rw [List.append_nil] at h₁; rw [← h₁]
      · have := G.ends k _ (t :: c) hf (h₁ ▸ ha) (by simp)
        rw [h₂, stops_append, this] at hst
        cases hst
    · rcases c with _ | ⟨t, c⟩
      · rw [List.append_nil] at h₁; rw [h₁]
      · have := G.ends k a (t :: c) ha (h₁ ▸ hf) (by simp)
        rw [h₂, stops_append, this] at hb
        cases hb
  unfold readForm
  rw [hn]
  simp only [key]

/-! ## Examples -/

/-- A parser whose forms are the runs of tokens that hold no `,` and no `;`. -/
def plain : Parser where
  keyword := (["let", "match"].contains ·)
  form _ ts := !ts.isEmpty && ts.all fun t => !stops [t]
  reads _ _ := 0
  nonempty _ := rfl
  ends _ a b _ h hb := by
    cases b with
    | nil => exact absurd rfl hb
    | cons t b =>
      simp only [Bool.and_eq_true, List.all_append, List.all_cons, Bool.not_eq_true'] at h
      rw [← h.2.2.1]
      cases t <;> rfl

/-- `select NAME from x + 1, rest`, each token at its number, as a macro may read it. -/
def query : List CTok :=
  [.word "SELECT" 0, .word "name" 1, .word "from" 2, .word "x" 3, .punct "+" 4, .number "1" 5, .punct "," 6,
    .word "rest" 7]

/-- Reads `select`, a name, `from` and an expression. -/
def readQuery : Reading (String × List CTok) :=
  .call (.word "select") fun _ => .call .name fun n => .call (.word "from") fun _ =>
    .call (.form .expr) fun e => .done (n, e)

/-- Words compare without case, and the expression stops before the `,`. -/
example : readQuery.run plain 8 query = .ok (("name", [.word "x" 3, .punct "+" 4, .number "1" 5]),
    [.punct "," 6, .word "rest" 7]) := by rfl

/-- A keyword is no name: the error is at it. -/
example : readQuery.run plain 8 [.word "select" 0, .word "match" 1] = .error 1 := by rfl

/-- With no token left, the error is at what closes the part. -/
example : readQuery.run plain 8 [.word "select" 0, .word "name" 1] = .error 8 := by rfl

/-- `{ x y, }` holds more than one expression: the error is at the `,` inside the group. -/
example : (Method.run plain 9 [.group .brace [.word "x" 1, .word "y" 2, .punct "," 3] 4 0] .bracedExpr) =
    .error 3 := by rfl

/-- Letters outside ASCII compare as they are. -/
example : isWord "é" (.word "É" 0) = false ∧ isWord "abc" (.word "aBC" 0) = true := by decide

end Stilt.Staging.Cursor
