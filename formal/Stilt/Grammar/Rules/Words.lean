import Stilt.Grammar.Rules.Tokens
import Stilt.Lexical.Stream

/-!
# The lexical rules that the grammar enforces

The lexical chapter says of some tokens where they can stand: a reserved one in no form of the
language, a name of one case where the grammar takes that case, a separator never for a comma. Each
is said here of the tokens of any text that parses, whichever production reads them.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The productions that hold tokens of any kind: the group and the block of a macro's use, and the
patterns and templates of a `syntax` declaration (syntax.macros). -/
def anyToken : List Name := [.paren, .bracket, .brace, .macroArm, .matcher, .templateItem]

/-- A check of the terminals of a production that a token of one of the classes `cs` can be read as.
-/
def readAs (cs : List Class) (q : Name → Term → Bool) (n : Name) : Bool :=
  (production n).every fun
    | .term t => !cs.any (t.classes.contains ·) || q n t
    | .node _ => true

theorem read_as {cs : List Class} {q : Name → Term → Bool} {n : Name} (h : readAs cs q n)
    {k r : Trees} {x : Option Seen} (hk : Occurs n k x) {t : Term} {a : Seen} {u : List Symbol}
    (ht : TokenAt t a r u k) (ha : a.class_ ∈ cs) : q n t := by
  have := every h hk (.term t) (by simp [ht.syms])
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  refine this.resolve_left fun hn => ?_
  rw [List.any_eq_true.2 ⟨_, ha, by simpa using (hk.takes ht).1⟩] at hn
  cases hn

/-- In a text that parses, of two tokens next to each other, only a macro's production reads the
first when no other lets the second follow it. -/
theorem read_in_macro {cs ds : List Class}
    (hc : Name.all.all (readAs cs fun n t => decide (n ∈ anyToken) || neverNext t ds n))
    {m : Name} {f : Trees} {pre post : List Seen} {a b : Seen}
    (h : parseAs m (pre ++ a :: b :: post) = .tree f) (ha : a.class_ ∈ cs) (hb : b.class_ ∈ ds) :
    ∃ n k x t r u, n ∈ anyToken ∧ Occurs n k x ∧ TokenAt t a r u k := by
  obtain ⟨n, k, x, t, r, u, hk, ht, hr⟩ := read_by h
  have hn := read_as (all_names hc n) hk ht ha
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hn
  exact ⟨n, k, x, t, r, u, hn.resolve_right fun hn => next_token hn hk ht (by simpa using hr) hb,
    hk, ht⟩

/-! ## Tokens of no form -/

/-- The reserved tokens stand in no form of the language: only a macro's productions read an `@`, a
`'` or a `#` (lexical.reserved-tokens). So `'a'` is no program but in one of them, and there is no
character literal (lexical.no-characters). A `$` is one of a `syntax` declaration's, or in a quote
a splice's or a spread's: `dollar_places` says where these stand. -/
theorem reserved_tokens {m : Name} {f : Trees} {pre post : List Seen} {a : Seen}
    (h : parseAs m (pre ++ a :: post) = .tree f) :
    (a.class_ ∈ [.punct .atSign, .punct .tick, .punct .hash] →
        ∃ n k x r u, n ∈ anyToken ∧ Occurs n k x ∧ TokenAt .token a r u k)
      ∧ (a.class_ ∈ [.punct .dollar, .spliceDollar, .spreadDollar] →
        ∃ n k x t r u, n ∈ [Name.macroArm, .matcher, .templateItem, .splice, .spread]
          ∧ Occurs n k x ∧ TokenAt t a r u k) := by
  obtain ⟨n, k, x, t, r, u, hk, ht, _⟩ := read_by h
  constructor
  · intro ha
    have := read_as (q := fun n t => decide (n ∈ anyToken) && t = .token)
      (all_names (by decide +kernel) n) hk ht ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨hn, rfl⟩ := this
    exact ⟨n, k, x, r, u, hn, hk, ht⟩
  · intro ha
    have := read_as (q := fun n _ => decide (n ∈ [Name.macroArm, .matcher, .templateItem, .splice,
      .spread])) (all_names (by decide +kernel) n) hk ht ha
    exact ⟨n, k, x, t, r, u, of_decide_eq_true this, hk, ht⟩

/-- There are no block comments (lexical.no-block-comments): `/*` begins with the token `/`, and
what comes after it is read on its own, so a `*` there is a token too. In a text that parses, only a
macro's production reads a `/` with a `*` just after it. -/
theorem no_block_comments :
    (∀ r : Text, next {} '/' ('*' :: r) = .ok (.token (.punct .slash) ['/'], ({} : State).past 1))
      ∧ ∀ {m : Name} {f : Trees} {pre post : List Seen} {a b : Seen},
        parseAs m (pre ++ a :: b :: post) = .tree f → a.class_ = .punct .slash →
        b.class_ = .punct .star →
        ∃ n k x t r u, n ∈ anyToken ∧ Occurs n k x ∧ TokenAt t a r u k := by
  constructor
  · intro r
    have hm : Punct.munch ('/' :: '*' :: r) = some .slash := by
      simp [Punct.munch, Punct.all, Punct.text, List.isPrefixOf]
    have hw : isWordStart '/' = false := by decide +kernel
    have hd : Char.isDigit '/' = false := by decide +kernel
    simp [next, readPunct, hm, hw, hd, State.punct, State.past, Punct.text]
  · intro m f pre post a b h ha hb
    exact read_in_macro (cs := [.punct .slash]) (ds := [.punct .star]) (by decide +kernel) h
      (by simp [ha]) (by simp [hb])

/-! ## Names -/

/-- Where the grammar takes a name of one case, one of the other case is a syntax error
(lexical.case.wrong-case). The names after `fn`, `syntax`, `macro`, `module` and `use` are
lowercase, those after `type`, `trait`, `const` and `effect` uppercase. So `fn Parse()` and `type
point` parse only as the tokens of a macro.

Missing from lexical.case.wrong-case: the fix that corrects the case. -/
theorem wrong_case {m : Name} {f : Trees} {pre post : List Seen} {a b : Seen}
    (h : parseAs m (pre ++ a :: b :: post) = .tree f)
    (hw : a.class_ ∈ [Class.keyword .fn, .keyword .syntax, .keyword .macro, .keyword .module,
        .keyword .use] ∧ b.class_ ∈ [Class.upper, .upperColon]
      ∨ a.class_ ∈ [Class.keyword .type, .keyword .trait, .keyword .const, .keyword .effect]
        ∧ b.class_ ∈ [Class.lower, .lowerColon] ++ wordClasses) :
    ∃ n k x t r u, n ∈ anyToken ∧ Occurs n k x ∧ TokenAt t a r u k := by
  rcases hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact read_in_macro (by decide +kernel) h ha hb
  · exact read_in_macro (by decide +kernel) h ha hb

/-- A name of one case is read as no name of the other, a field's name is lowercase and a variant's
uppercase (lexical.case.wrong-case). -/
theorem names_by_case {n : Name} {k : Trees} {x : Option Seen} (h : Occurs n k x) :
    (∀ {t a r u}, TokenAt t a r u k → a.class_ ∈ [Class.lower, .lowerColon] ++ wordClasses →
        t ∉ [Term.upper, .upperColon])
      ∧ (∀ {t a r u}, TokenAt t a r u k → a.class_ ∈ [Class.upper, .upperColon] →
        t ∈ [Term.upper, .upperColon, .token])
      ∧ (n = .field → k.syms.head? = some (.term .lower))
      ∧ (n = .variant → k.syms.head? = some (.term .upper)) := by
  refine ⟨fun ht ha => ?_, fun ht ha => ?_, ?_, ?_⟩
  · exact of_decide_eq_true (read_as (q := fun _ t => decide (t ∉ [Term.upper, .upperColon]))
      (all_names (by decide +kernel) n) h ht ha)
  · exact of_decide_eq_true (read_as (q := fun _ t =>
      decide (t ∈ [Term.upper, .upperColon, .token])) (all_names (by decide +kernel) n) h ht ha)
  · rintro rfl
    obtain ⟨s, v, r, hs, _, hq⟩ := by_head (q := fun s _ => s = .term .lower) (by decide +kernel) h
    simpa [hs] using hq
  · rintro rfl
    obtain ⟨s, v, r, hs, _, hq⟩ := by_head (q := fun s _ => s = .term .upper) (by decide +kernel) h
    simpa [hs] using hq

/-! ## Contextual keywords -/

/-- At no point can a production take both a contextual keyword and a name before its `:`. -/
def wordWatch : Watch Unit where
  start := ()
  step _ _ := ()
  fine r _ := !r.heads.contains (.term .lowerColon)
    || r.heads.all fun | .term (.word _) => false | _ => true

theorem words_checked : Name.all.all wordWatch.check := by decide +kernel

/-- Where a production can take a contextual keyword, that word is the keyword and never a name. -/
theorem keyword_first {n : Name} {k r : Trees} {x : Option Seen} (h : Occurs n k x) {t : Term}
    {a : Seen} {u : List Symbol} (ht : TokenAt t a r u k) {w : Contextual}
    (hw : .term (.word w) ∈ (pointAt n u).heads) (ha : a.class_ ∈ [Class.word w, .wordColon w]) :
    t = .word w := by
  have hg : (pointAt n u).Gen (.term t :: r.syms) :=
    gen_pointAfter.1 ⟨_, List.mem_singleton_self _, ht.syms ▸ h.gen⟩
  have hf := Watch.check_at (all_names words_checked n) (Watch.at_pointAfter (w := wordWatch) .start
    ⟨_, List.mem_singleton_self _, ht.syms ▸ h.gen⟩)
  obtain ⟨hm, hs⟩ := h.takes ht
  have hc : a.class_ ∈ (Term.word w).classes := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha <;> rw [ha] <;> cases w <;> decide
  have hs := hs.resolve_right fun hs => hs _ hw rfl hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  cases t with
  | word w' =>
    have : ∀ w w' : Contextual, (Class.word w ∈ (Term.word w').classes
        ∨ Class.wordColon w ∈ (Term.word w').classes) → w' = w := by
      intro w w'
      cases w' <;> simp [Term.classes] <;> intro h <;> simp [h]
    rcases ha with ha | ha <;> rw [ha] at hm
    · exact congrArg Term.word (this w w' (.inl hm))
    · exact congrArg Term.word (this w w' (.inr hm))
  | lowerColon =>
    have hl : (pointAt n u).heads.contains (.term .lowerColon) = true := by
      simpa using Point.mem_heads hg
    have hf : (!(pointAt n u).heads.contains (.term .lowerColon) || (pointAt n u).heads.all _)
      = true := hf
    rw [hl] at hf
    exact absurd (List.all_eq_true.1 hf _ hw) (by simp)
  | upperColon => rcases ha with ha | ha <;> rw [ha] at hm <;> simp [Term.classes] at hm
  | recordBrace => rcases ha with ha | ha <;> rw [ha] at hm <;> simp [Term.classes] at hm
  | armsBrace => rcases ha with ha | ha <;> rw [ha] at hm <;> simp [Term.classes] at hm
  | _ => cases hs

/-- In a row, a word that begins an element and is `io` could always be the label. -/
def rowWatch : Watch Bool where
  start := false
  step _ s := s = tok .dot
  fine r b := b || r.heads.contains (.term (.word .io)) || r.heads.all fun
    | .term t => !t.classes.contains (.word .io) && !t.classes.contains (.wordColon .io)
    | .node _ => true

/-- Outside its positions a contextual keyword is a name (lexical.contextual-keywords.as-names): a
name can be any of these words. In a row, `io` is always the label, but after a `.`, where it is a
name in a path. Where a parameter can be marked `escaping`, that word is the mark, so no parameter
has that name. After `without` comes a limit, and no other name. -/
theorem contextual_names :
    (∀ c ∈ wordClasses, c ∈ Term.lower.classes)
      ∧ (∀ {k x t a r u}, Occurs .row k x → TokenAt t a r u k → u.getLast? ≠ some (tok .dot) →
        a.class_ ∈ [Class.word .io, .wordColon .io] → t = .word .io)
      ∧ (∀ {n k x t a r u}, Occurs n k x → TokenAt t a r u k →
        .term (.word .escaping) ∈ (pointAt n u).heads →
        a.class_ ∈ [Class.word .escaping, .wordColon .escaping] → t = .word .escaping)
      ∧ ∀ {k x t a r u b}, Occurs .limits k x → TokenAt t a r u k →
        a.class_ ∈ [Class.word .without, .wordColon .without] → r.yield.head?.or x = some b →
        b.class_ ∉ [Class.lower, .lowerColon] := by
  refine ⟨by decide, fun {k x t a r u} hk ht hu ha => ?_,
    fun hk ht hw ha => keyword_first hk ht hw ha, fun hk ht ha hb => ?_⟩
  · have hs := ht.syms ▸ hk.gen
    have hf := Watch.check_at (w := rowWatch) (n := .row) (by decide +kernel)
      (Watch.at_pointAfter .start (u := u) ⟨_, List.mem_singleton_self _, hs⟩)
    have hg := Point.mem_heads (gen_pointAfter.1 ⟨_, List.mem_singleton_self _, hs⟩)
    have hu : u.foldl rowWatch.step rowWatch.start = false := by
      rcases List.eq_nil_or_concat u with rfl | ⟨v, s, rfl⟩
      · rfl
      · simpa [rowWatch] using hu
    rw [hu] at hf
    simp only [rowWatch, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at hf
    refine keyword_first hk ht (hf.resolve_right fun hf => ?_) ha
    have hf := List.all_eq_true.1 hf _ hg
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    exact ha.elim (fun e => hf.1 (e ▸ (hk.takes ht).1)) fun e => hf.2 (e ▸ (hk.takes ht).1)
  · exact next_token (read_as (n := .limits)
      (q := fun n t => neverNext t [Class.lower, .lowerColon] n) (by decide +kernel) hk ht ha)
      hk ht hb

/-! ## Separators -/

/-- A terminator never stands for a comma (lexical.terminators-never-replace-commas): no form whose
parts are separated by commas has a separator, on one line or on several, a type, a field and a
pattern among them. An expression has one only in the arms of a `match` or the functions of a
handler, so no literal of a record has one. A terminator is on the line of the token before
it, and that is where the error is. -/
theorem commas_stay {n : Name} {k : Trees} {x : Option Seen} (h : Occurs n k x) :
    (.term .sep ∈ k.syms → n ∈ [Name.file, .item, .trait, .effect, .syntax, .block, .postfix false,
        .unary false] ++ anyToken)
      ∧ (n = .postfix false → .term .sep ∈ k.syms →
        k.syms.head? ∈ [some (word .match), some (word .handler), some (word .comptime)])
      ∧ ∀ t, (terminator t).line = t.line ∧ (terminator t).tok = .punct .semi := by
  have hc := all_names (q := fun n => decide (n ∈ [Name.file, .item, .trait, .effect, .syntax,
    .block, .postfix false, .unary false] ++ anyToken) || (production n).every (· ≠ .term .sep))
    (by decide +kernel) n
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun hs => hc.resolve_right fun hn => lacks _ hn h hs, ?_, fun t => ⟨rfl, rfl⟩⟩
  rintro rfl hm
  obtain ⟨s, v, r, hs, hv, hq⟩ := by_head (q := fun s r => decide (some s ∈
    [some (word .match), some (word .handler), some (word .comptime)])
    || (s ≠ .term .sep && r.every (· ≠ .term .sep))) (by decide +kernel) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rw [hs, List.head?_cons]
  refine hq.resolve_right fun hn => ?_
  rcases List.mem_cons.1 (hs ▸ hm) with e | hm
  · exact hn.1 e.symm
  · simpa using Rx.every_spec hv hn.2 _ hm

/-- A `;` separates statements and items, as a terminator does, and a header's path from its
`without` clause (lexical.explicit-separators). The parser can't tell one from a terminator, which
is the same token.

Missing from lexical.explicit-separators: that `stilt fmt` never writes one. -/
theorem explicit_separators :
    (∀ t, (terminator t).tok = .punct .semi)
      ∧ (production .file).Gen [node .item, .term .sep, node .item, .term .endOfFile]
      ∧ (production .block).Gen
        [tok .lbrace, node .stmt, .term .sep, node .stmt, tok .rbrace]
      ∧ (production .file).Gen
        [word .module, .term .lower, .term .sep, node .limits, .term .endOfFile] := by
  exact ⟨fun _ => rfl, gen_of_nullable (by decide +kernel), gen_of_nullable (by decide +kernel),
    gen_of_nullable (by decide +kernel)⟩

end Stilt.Grammar
