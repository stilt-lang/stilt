import Stilt.Grammar.Rules.Occurs
import Stilt.Lexical.Terminators

/-!
# The rules of programs and declarations

What the chapter says of files, items and declarations beside its productions, as theorems about
every tree of the grammar. Each is about a production wherever it occurs, so it holds in every
program, and a text that breaks one has no tree. `Stilt.Grammar.DeclExamples` has texts that each
rule rejects, with the place of the error.
-/

namespace Stilt.Grammar

open Stilt.Lexical

variable {n : Name} {k : Trees} {x : Option Seen}

/-! ## Files and items -/

/-- A file is a module header followed by items, or items alone (syntax.programs). `module` stands
only at the start, a file without it is items and separators alone, and a separator comes before
each item but one that begins the file. -/
theorem file_items (h : Occurs .file k x) :
    Preceded (· = none) (· = word .module) k.syms
      ∧ (word .module ∈ k.syms
        ∨ ∀ s ∈ k.syms, s = node .item ∨ s = .term .sep ∨ s = .term .endOfFile)
      ∧ Preceded (fun s => s = none ∨ s = some (.term .sep)) (· = node .item) k.syms := by
  refine ⟨preceded (by decide +kernel) h, ?_, preceded (by decide +kernel) h⟩
  have := flags [(· = word .module),
      fun s => !(s = node .item ∨ s = .term .sep ∨ s = .term .endOfFile)]
    (fun | [a, b] => a || !b | _ => false) (by decide +kernel) h
  simp only [List.map_cons, List.map_nil, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    exists_eq_right, Bool.not_eq_true', List.any_eq_false, Bool.decide_or, Bool.not_or,
    Bool.and_eq_true, decide_eq_false_iff_not, not_and, Classical.not_not] at this
  refine this.imp id fun h s hs => ?_
  have := h s hs
  by_cases h₁ : s = node .item
  · exact .inl h₁
  · by_cases h₂ : s = .term .sep
    · exact .inr (.inl h₂)
    · exact .inr (.inr (this h₁ h₂))

/-- The members of a trait impl take no `pub` (syntax.programs): an impl with a `for` holds
`implMember`s alone, and none of those has a `pub`, nor has the function or the constant in it. -/
theorem trait_impl_no_pub :
    (∀ {k x}, Occurs .item k x → word .for ∈ k.syms → node .inherentMember ∉ k.syms)
      ∧ ∀ n ∈ [Name.implMember, .fn, .const], ∀ {k x}, Occurs n k x → word .pub ∉ k.syms := by
  refine ⟨fun h hf => ?_, fun n hn k x h => ?_⟩
  · have := members [word .for, node .inherentMember] (fun | [a, b] => !a || !b | _ => false)
      (by decide +kernel) h
    simpa [hf] using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> exact lacks _ (by decide +kernel) h

/-- What ends the declaration of a function: its body, or `= ?`. -/
def bodies : List Symbol := [node .block, tok .question]

/-- Only a module's function can be exported or foreign (syntax.extern-functions): `extern` stands
in no production but `item`, and before a `fn` there. -/
theorem extern_items (h : Occurs n k x) :
    (word .extern ∈ k.syms → n = .item)
      ∧ Followed (· = word .extern) (· = some (word .fn)) k.syms := by
  have hc := all_names (q := fun n => (n = .item || (production n).every (· ≠ word .extern))
    && nextIs (· = word .extern) (· = some (word .fn)) n) (by decide +kernel) n
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  exact ⟨fun hs => hc.1.resolve_right fun hn => lacks _ hn h hs, followed hc.2 h⟩

/-- An exported function is `pub extern fn` with a body, and a foreign function an `extern fn`
without one (syntax.extern-functions). A foreign function has no `where` clause and no `= ?`, its C
symbol comes last, after a `=`, and only a foreign function has one. -/
theorem foreign_function (h : Occurs .item k x) (he : word .extern ∈ k.syms) :
    ((∃ s ∈ bodies, s ∈ k.syms) → word .pub ∈ k.syms ∧ .term .str ∉ k.syms)
      ∧ (node .whereClause ∈ k.syms → ∃ s ∈ bodies, s ∈ k.syms)
      ∧ Preceded (· = some (tok .eq)) (· = .term .str) k.syms
      ∧ Followed (· = .term .str) (· = none) k.syms := by
  have := members [word .extern, node .block, tok .question, word .pub, .term .str,
      node .whereClause]
    (fun | [e, b, q, p, s, w] => !e || ((!(b || q) || p && !s) && (!w || b || q)) | _ => false)
    (by decide +kernel) h
  refine ⟨?_, ?_, preceded (by decide +kernel) h, followed (by decide +kernel) h⟩
  · simp only [bodies, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    intro hb
    simp only [List.map_cons, List.map_nil, he, decide_true, Bool.not_true, Bool.false_or] at this
    rcases hb with hb | hb <;> simp_all
  · simp only [bodies, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    intro hw
    simp only [List.map_cons, List.map_nil, he, hw, decide_true, Bool.not_true,
    Bool.false_or] at this
    simp_all

/-- A C symbol has no interpolation, and no function without `extern` has one
(syntax.extern-functions). -/
theorem symbol_foreign :
    (∀ {k x}, Occurs .item k x → .term .str ∈ k.syms → word .extern ∈ k.syms)
      ∧ ∀ n ∈ [Name.item, .fn], ∀ {k x}, Occurs n k x → .term .strHead ∉ k.syms := by
  refine ⟨fun h hs => ?_, fun n hn k x h => ?_⟩
  · have := members [.term .str, word .extern] (fun | [a, b] => !a || b | _ => false)
      (by decide +kernel) h
    simpa [hs] using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact lacks _ (by decide +kernel) h

/-! ## Functions, effects and generics -/

/-- An operation of an effect has no generics and no body (syntax.declarations): in no program has
it a `<`, a block or a `= ?`, a clause included. -/
theorem operation_bare (h : Occurs .operation k x) :
    ∀ s ∈ [node .generics, tok .lt, node .block, tok .eq, tok .question, node .whereClause,
      node .limits], s ∉ k.syms := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact lacks _ (by decide +kernel) h

/-- Only a function's result can be `inout T` (syntax.projection-results): a `fn`, a trait's member
and a foreign function can have an `inout` after their `->`, and no other production can, a function
type's among them. Its type comes next. -/
theorem projection_results (h : Occurs n k x) :
    Followed (· = tok .arrow) (· ∈ [some (node .type), some (word .inout)]) k.syms
      ∧ ∀ u v, k.syms = u ++ tok .arrow :: word .inout :: v →
        n ∈ [Name.fn, .traitMember, .item] ∧ v.head? = some (node .type) := by
  have hc := all_names (q := fun n =>
    nextIs (· = tok .arrow) (· ∈ [some (node .type), some (word .inout)]) n
    && betweenIs (· = tok .arrow) (· = word .inout) (· = some (node .type)) n
    && (decide (n ∈ [Name.fn, .traitMember, .item])
      || nextIs (· = tok .arrow) (· ≠ some (word .inout)) n)) (by decide +kernel) n
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  refine ⟨followed hc.1.1 h, fun u v hs => ⟨?_, ?_⟩⟩
  · refine of_decide_eq_true (hc.2.resolve_right fun hn => ?_)
    simpa using followed hn h _ _ _ hs (by simp)
  · simpa using between hc.1.2 h hs (by simp) (by simp)

/-- A list written `<…>` holds at least one element (syntax.generic-lists): in every production, a
`<` has something other than the closing `>` after it. -/
theorem angles_hold_one (h : Occurs n k x) :
    Followed (· = tok .lt) (fun s => s ≠ none ∧ s ≠ some (.term .close)) k.syms :=
  followed (all_names (by decide +kernel) n) h

/-- A row variable, a lowercase generic without a type, is a function's alone
(syntax.lowercase-generics): the lists that can hold one are those of `generics`, which the
declarations of functions and procedural macros have. In the lists of a type and of an impl, a
`lower` has its type after it, so it is a value parameter. -/
theorem row_variables (h : Occurs n k x) :
    (node .generic ∈ k.syms → n = .generics)
      ∧ (node .generics ∈ k.syms → n ∈ [Name.fn, .traitMember, .item, .macro])
      ∧ (n ∈ [Name.typeDecl, .item] → ∀ u a v, k.syms = u ++ a :: .term .lower :: v →
        a ∈ [tok .lt, tok .comma] → v.head? = some (tok .colon)) := by
  have hc := all_names (q := fun n =>
    (n = .generics || (production n).every (· ≠ node .generic))
    && (decide (n ∈ [Name.fn, .traitMember, .item, .macro])
      || (production n).every (· ≠ node .generics))
    && (!decide (n ∈ [Name.typeDecl, .item]) || betweenIs (· ∈ [tok .lt, tok .comma])
      (· = .term .lower) (· = some (tok .colon)) n)) (by decide +kernel) n
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun hs => hc.1.1.resolve_right fun hn => lacks _ hn h hs,
    fun hs => hc.1.2.resolve_right fun hn => lacks _ hn h hs, fun hn u a v hs ha => ?_⟩
  simpa using between (hc.2.resolve_left (by simp [hn])) h hs (by simpa using ha) (by simp)

/-- A trait's parameters, an effect's and a function type's generics are type parameters only
(syntax.lowercase-generics, syntax.polymorphic-function-types, generics.value-parameter-positions):
their productions have no `lower` at all, neither a row variable nor a value parameter. A pack is a
list of types, so an `Upper` follows its `..` in every list of generics. -/
theorem type_parameters_only (h : Occurs n k x) :
    (n ∈ [Name.trait, .effect, .fnType] → .term .lower ∉ k.syms)
      ∧ (n ∈ [Name.generic, .typeDecl, .trait, .effect] →
        Followed (· = tok .dotDot) (· = some (.term .upper)) k.syms) := by
  have hc := all_names (q := fun n =>
    (!decide (n ∈ [Name.trait, .effect, .fnType]) || (production n).every (· ≠ .term .lower))
    && (!decide (n ∈ [Name.generic, .typeDecl, .trait, .effect])
      || nextIs (· = tok .dotDot) (· = some (.term .upper)) n)) (by decide +kernel) n
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  exact ⟨fun hn => lacks _ (hc.1.resolve_left (not_not_intro hn)) h,
    fun hn => followed (hc.2.resolve_left (not_not_intro hn)) h⟩

/-- An `escaping` parameter has a name and a type written with `fn`, and no mode
(syntax.escaping-parameters): after `escaping` come a `lower`, a `:` and a `fnType`, and before it
the `(` or the `,` of the list of parameters. -/
theorem escaping_parameter (h : Occurs n k x) {u v : List Symbol}
    (hs : k.syms = u ++ .term (.word .escaping) :: v) :
    [.term .lower, tok .colon, node .fnType] <+: v
      ∧ (u.getLast? = some (tok .lparen) ∨ u.getLast? = some (tok .comma)) := by
  have hc := all_names (q := fun n =>
    runIs (.term (.word .escaping)) [.term .lower, tok .colon, node .fnType] n
    && prevIs (fun s => s = some (tok .lparen) ∨ s = some (tok .comma))
      (· = .term (.word .escaping)) n) (by decide +kernel) n
  simp only [Bool.and_eq_true] at hc
  exact ⟨comes_after hc.1 h hs, by simpa using preceded hc.2 h _ _ _ hs (by simp)⟩

/-- The parameters of a type, of a trait and of an effect are plain names (syntax.bounds-placement):
their declarations have no bound and no `where` clause. A bound is a function's or an impl's: in its
generics or its `where` clause. A function type's generics and a bound test have bounds too. -/
theorem bounds_places (h : Occurs n k x) (hs : node .bound ∈ k.syms) :
    n ∈ [Name.generic, .whereBound, .nextBound, .item, .fnType, .if] := by
  have hc := all_names (q := fun n =>
    decide (n ∈ [Name.generic, .whereBound, .nextBound, .item, .fnType, .if])
      || (production n).every (· ≠ node .bound)) (by decide +kernel) n
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  exact hc.resolve_right fun hn => lacks _ hn h hs

/-- What the grammar reads and later checks reject (syntax.bounds-placement): a pack among a trait's
parameters, a pack before a type's last parameter with a second one, a `where` clause on a trait's
function, a bound in one on a name alone, and a receiver with a written type or without. -/
theorem read_and_checked_later : ∀ e ∈ ([
      (.trait, [word .trait, .term .upper, tok .lt, tok .dotDot, .term .upper, .term .close,
        tok .lbrace, tok .rbrace]),
      (.typeDecl, [word .type, .term .upper, tok .lt, tok .dotDot, .term .upper, tok .comma,
        .term .upper, tok .comma, tok .dotDot, .term .upper, .term .close, tok .eq, tok .question]),
      (.traitMember, [word .fn, .term .lower, tok .lparen, tok .rparen, node .whereClause]),
      (.whereBound, [.term .upper, tok .colon, node .bound]),
      (.fn, [word .fn, .term .lower, tok .lparen, word .self, tok .colon, node .type, tok .rparen,
        node .block]),
      (.fn, [word .fn, .term .lower, tok .lparen, word .self, tok .rparen, node .block])]
      : List (Name × List Symbol)), (production e.1).Gen e.2 := by
  have h : ∀ (l : List (Name × List Symbol)),
      (l.all fun e => (Grammar.pointAfter [production e.1] e.2).nullable) →
      ∀ e ∈ l, (production e.1).Gen e.2 :=
    fun l hl e he => gen_of_nullable (List.all_eq_true.1 hl e he)
  exact h _ (by decide +kernel)

/-- A type's variants have a `|` among them, and one after which a variant always comes, so a single
variant has it before its name (syntax.variants). A payload has at least one field. -/
theorem variants :
    (∀ {k x}, Occurs .typeDecl k x → node .variant ∈ k.syms → tok .pipe ∈ k.syms)
      ∧ (∀ {k x}, Occurs .typeDecl k x →
        Followed (· = tok .pipe) (· = some (node .variant)) k.syms)
      ∧ ∀ {k x}, Occurs .variant k x →
        Followed (· = tok .lparen) (· = some (node .payload)) k.syms := by
  refine ⟨fun h hs => ?_, followed (by decide +kernel), followed (by decide +kernel)⟩
  have := members [node .variant, tok .pipe] (fun | [a, b] => !a || b | _ => false)
    (by decide +kernel) h
  simpa [hs] using this

/-! ## Clauses -/

/-- A clause of a header, after a `;` or not. -/
def clause (b : Bool) : List Symbol :=
  if b then [.term .sep, node .limits] else [node .limits]

/-- A header can hold any number of `limits`, each after a `;` or not, and one of them can name a
limit twice (syntax.limit-clauses). So the parser reads both, and they are errors after it. -/
theorem limits_repeated :
    (∀ bs : List Bool, (production .file).Gen
      ([word .module, .term .lower] ++ (bs.flatMap clause ++ [.term .endOfFile])))
      ∧ ∀ l ∈ word .unsafe :: Side.limit.heads,
        (production .limits).Gen [.term (.word .without), l, tok .comma, l] := by
  let first := Grammar.pointAfter [production .file] [word .module, .term .lower]
  let after := first.next (node .limits)
  have h₁ : ∀ b, Grammar.pointAfter first (clause b) = after := by decide +kernel
  have h₂ : ∀ b, Grammar.pointAfter after (clause b) = after := by decide +kernel
  have h₃ : (first.next (.term .endOfFile)).nullable
      ∧ (after.next (.term .endOfFile)).nullable := by decide +kernel
  have h₄ : ∀ bs : List Bool, Grammar.pointAfter after (bs.flatMap clause) = after := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.flatMap_cons, pointAfter_append, h₂, ih]
  refine ⟨fun bs => gen_of_nullable ?_, fun l hl => gen_of_nullable ?_⟩
  · rw [pointAfter_append, pointAfter_append]
    cases bs with
    | nil => exact h₃.1
    | cons b bs =>
      rw [List.flatMap_cons, pointAfter_append, h₁, h₄]
      exact h₃.2
  · have hc : (word .unsafe :: Side.limit.heads).all fun l => (Grammar.pointAfter
        [production .limits] [.term (.word .without), l, tok .comma, l]).nullable := by
      decide +kernel
    exact List.all_eq_true.1 hc l hl

/-- A `where` clause starts on the line where its signature ends (syntax.limit-clauses): no
production has a separator before one, and a newline between a signature, whose last token ends an
expression or a type, and its `where` puts one there. A `without` and a limit continue the line
before them. -/
theorem where_on_its_line :
    (∀ {n k x}, Occurs n k x →
      Preceded (· ∉ [none, some (.term .sep)]) (· = node .whereClause) k.syms)
      ∧ ∀ (u w : List Placed) (t c : Placed), t.line < c.line →
        (c.tok = .keyword .where → t.tok.endsExpression →
          (∀ a, BeginsLine (u ++ [t]) a → a.tok ≠ .punct .atSign) →
          ¬ Innermost (marks (u ++ [t])) .paren → ¬ Innermost (marks (u ++ [t])) .square →
          Terminates u t (c :: w))
        ∧ (∀ m, c.tok = .lower Contextual.without.text → w.head? = some m → m.line = c.line →
          m.tok.isLimit → ¬ Terminates u t (c :: w)) := by
  refine ⟨fun h => preceded (all_names (by decide +kernel) _) h, fun u w t c hl => ⟨?_, ?_⟩⟩
  · intro hc he ha hp hq
    exact ⟨he, ⟨c, w, rfl, hl, by simp [continues, hc]⟩, ha, hp, hq⟩
  · intro m hc hm hmc hlim h
    obtain ⟨c', w', e, _, hn⟩ := h.next
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    simp [continues, hc, hm, hmc, hlim] at hn

/-! ## Macros -/

/-- `$` stands only in the patterns and the templates of a `syntax` declaration, or begins a splice
or a spread (syntax.macro-checks). `classify` gives a `$` the class of either inside the braces of a
quote alone. -/
theorem dollar_places (h : Occurs n k x) :
    (tok .dollar ∈ k.syms → n ∈ [Name.macroArm, .matcher, .templateItem])
      ∧ (.term .splice ∈ k.syms → n = .splice) ∧ (.term .spread ∈ k.syms → n = .spread)
      ∧ (node .macroArm ∈ k.syms → n = .syntax)
      ∧ (node .matcher ∈ k.syms → n ∈ [Name.macroArm, .matcher])
      ∧ (node .templateItem ∈ k.syms → n ∈ [Name.macroArm, .templateItem]) := by
  let at_ : List (Symbol × List Name) := [(tok .dollar, [.macroArm, .matcher, .templateItem]),
    (.term .splice, [.splice]), (.term .spread, [.spread]), (node .macroArm, [.syntax]),
    (node .matcher, [.macroArm, .matcher]), (node .templateItem, [.macroArm, .templateItem])]
  have hc : ∀ e ∈ at_, e.1 ∈ k.syms → n ∈ e.2 := by
    intro e he hs
    have := all_names (q := fun n => at_.all fun e => decide (n ∈ e.2)
      || (production n).every (· ≠ e.1)) (by decide +kernel) n
    have := List.all_eq_true.1 this e he
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_right fun hn => lacks _ hn h hs
  simpa [at_] using hc

/-- A procedural macro's result type is written (syntax.macro-checks), and a fragment's kind is a
`lower`, an `Upper` or `type`. -/
theorem macro_result (h : Occurs .macro k x) :
    tok .arrow ∈ k.syms ∧ Followed (· = tok .arrow) (· = some (node .type)) k.syms := by
  refine ⟨?_, followed (by decide +kernel) h⟩
  have := members [tok .arrow] (fun | [a] => a | _ => false) (by decide +kernel) h
  simpa using this

theorem fragment_kinds (h : Occurs .matcher k x) :
    Followed (· = tok .colon) (· ∈ [some (.term .lower), some (.term .upper), some (word .type)])
      k.syms := followed (by decide +kernel) h

/-! ## Paths -/

/-- The names of a path after its first, each after a `.`. -/
def pathEnd : List Term → List Symbol
  | [] => []
  | t :: ts => tok .dot :: .term t :: pathEnd ts

/-- A `use` takes a `lower`, then names of either case, each after a `.`, and nothing else
(syntax.paths). So a `use` of an item parses, and name resolution reports it. -/
theorem use_path {w : List Symbol} : (production .item).Gen (word .use :: w)
    ↔ ∃ ts, w = .term .lower :: pathEnd ts ∧ ∀ t ∈ ts, t = .lower ∨ t = .upper := by
  have ha : Rx.after (word .use) (production .item) = [Side.usePath] := by decide +kernel
  rw [Rx.gen_cons, ha]
  simp only [List.mem_singleton, exists_eq_left]
  have more : ∀ {w}, (Side.many [Side.p .dot, Side.any [Side.t .lower, Side.t .upper]]).Gen w
      ↔ ∃ ts, w = pathEnd ts ∧ ∀ t ∈ ts, t = .lower ∨ t = .upper := by
    intro w
    constructor
    · intro h
      generalize hr : Side.many [Side.p .dot, Side.any [Side.t .lower, Side.t .upper]] = r at h
      induction h with
      | none => exact ⟨[], rfl, by simp⟩
      | more ha _ _ ih =>
        cases hr
        obtain ⟨ts, rfl, hts⟩ := ih rfl
        cases ha with
        | seq h₁ h₂ =>
          cases h₁
          cases h₂ with
          | left h => cases h; exact ⟨.lower :: ts, rfl, by simpa using hts⟩
          | right h => cases h; exact ⟨.upper :: ts, rfl, by simpa using hts⟩
      | _ => cases hr
    · rintro ⟨ts, rfl, hts⟩
      induction ts with
      | nil => exact .none
      | cons t ts ih =>
        refine .more (u := [tok .dot, .term t]) (.seq (u := [_]) (.sym _) ?_)
          (ih fun s hs => hts s (List.mem_cons_of_mem _ hs))
        rcases hts t List.mem_cons_self with rfl | rfl
        · exact .left (.sym _)
        · exact .right (.sym _)
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      obtain ⟨ts, rfl, hts⟩ := more.1 h₂
      exact ⟨ts, rfl, hts⟩
  · rintro ⟨ts, rfl, hts⟩
    exact .seq (u := [_]) (.sym _) (more.2 ⟨ts, rfl, hts⟩)

end Stilt.Grammar
