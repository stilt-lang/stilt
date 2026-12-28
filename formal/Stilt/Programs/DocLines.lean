import Stilt.Grammar.Placement

/-!
# The docs, examples and properties of a file

`Stilt.Grammar` parses doc comments with the file that holds them. This module proves what
chapters 4 and 19 ask of what it parses: in a file that parses, every run of `///` comments
documents the declaration on the next line (`doc_documents`); a doc line is an example or a
property exactly when its text begins with `ex:` or `prop:` (`example_line_iff`,
`prop_line_iff`); and a property is a closure literal whose parameters are typed values
(`misformed_nil_iff`), or E0332.
-/

namespace Stilt.Programs

open Stilt.Lexical Stilt.Grammar

/-! ## Docs -/

/-- The tokens of a file and its doc comments, as `read` takes them. -/
def codeOf (cs : Text) : List Placed := before (lex cs).2 (placed cs)

/-- The docs of a file without lexical errors, each a run of its doc comments. -/
def docsOf (cs : Text) : List (List DocComment) := runs (codeOf cs) (docComments 0 1 (lex cs).1)

/-- Every run has its token among a file's. -/
theorem merge_mem (ts : List Placed) {r : List DocComment} : ∀ (fuel : Nat)
    {rs : List (List DocComment)} {us : List Seen}, rs.length + us.length ≤ fuel → r ∈ rs →
      ∃ c, docToken ts r c ∈ merge ts fuel rs us
  | 0, rs, _, hf, h => by
    obtain rfl : rs = [] := List.length_eq_zero_iff.1 (by omega)
    exact nomatch h
  | fuel + 1, [], _, _, h => nomatch h
  | fuel + 1, s :: rs, [], hf, h => by
    simp only [merge]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨c, hc⟩ := merge_mem ts fuel (us := []) (by simp at hf ⊢; omega) h
      exact ⟨c, List.mem_cons_of_mem _ hc⟩
  | fuel + 1, s :: rs, u :: us, hf, h => by
    simp only [merge]
    split
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self⟩
      · obtain ⟨c, hc⟩ := merge_mem ts fuel (us := u :: us)
          (by simp only [List.length_cons] at hf ⊢; omega) h
        exact ⟨c, List.mem_cons_of_mem _ hc⟩
    · obtain ⟨c, hc⟩ := merge_mem ts fuel (rs := s :: rs) (us := us)
        (by simp only [List.length_cons] at hf ⊢; omega) h
      exact ⟨c, List.mem_cons_of_mem _ hc⟩

theorem parseFile_tree {cs : Text} {f : Forest Term Name Seen} (h : parseFile cs = .tree f) :
    (lex cs).2 = none ∧ parseTokens .file (read cs) = .tree f := by
  unfold parseFile at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i hes heq
      cases h
      refine ⟨?_, heq⟩
      simp only [List.append_eq_nil_iff, lexicalErrors] at hes
      cases hl : (lex cs).2 with
      | none => rfl
      | some e => rw [hl] at hes; exact nomatch hes.1.1
    · cases h

/-- **Every doc of a file that parses documents a declaration** (program.doc-comments): it is a run
of `///` comments on consecutive lines, each alone on its line, code follows on the line after its
last, and the token after it begins a declaration. A doc comment anywhere else is a syntax error.

Missing from program.doc-comments: the declaration's summary, which is the first line. -/
theorem doc_documents {cs : Text} {f : Forest Term Name Seen} (h : parseFile cs = .tree f) :
    ∀ r ∈ docsOf cs, Run (codeOf cs) r ∧ attached (codeOf cs) r = true ∧
      ∃ u d e v, Grammar.read cs = u ++ d :: e :: v ∧ d.docs = r.map (docText ·.text) ∧
        e.class_ ∈ declares := by
  intro r hr
  obtain ⟨hl, hp⟩ := parseFile_tree h
  obtain ⟨hdoc, hstray⟩ := docs_placed (parseTokens_eq_tree.1 hp)
  have hread : Grammar.read cs = merge (codeOf cs) ((docsOf cs).length +
      (classify (endOfFile (codeOf cs)) (grammarTokens (codeOf cs))).length) (docsOf cs)
      (classify (endOfFile (codeOf cs)) (grammarTokens (codeOf cs))) := by
    unfold Grammar.read docsOf codeOf
    simp only [hl]
  obtain ⟨c, hc⟩ := merge_mem (codeOf cs) _ (Nat.le_refl _) hr
  rw [← hread] at hc
  have hclass : attached (codeOf cs) r ∧ c.any (· ∈ declares) := by
    refine Classical.byContradiction fun hn => hstray _ hc ?_
    simp only [docToken, ite_eq_right hn]
  obtain ⟨u, v, huv⟩ := List.append_of_mem hc
  obtain ⟨e, w, rfl, he⟩ := hdoc _ _ _ huv (by simp only [docToken, ite_eq_left hclass])
  exact ⟨(runs_spec _ _).1 r hr, hclass.1, u, _, e, w, huv, rfl, he⟩

/-! ## Examples and properties -/

/-- `k` spaces. -/
def spaces (k : Nat) : Text := List.replicate k ' '

theorem spaces_split (w : Text) :
    w = spaces (w.takeWhile (· = ' ')).length ++ w.drop (w.takeWhile (· = ' ')).length ∧
      (w.drop (w.takeWhile (· = ' ')).length).head? ≠ some ' ' := by
  induction w with
  | nil => exact ⟨rfl, nofun⟩
  | cons c w ih =>
    by_cases hc : c = ' '
    · subst hc
      simp only [List.takeWhile_cons, decide_true, ite_true, List.length_cons, List.drop_succ_cons]
      exact ⟨congrArg (' ' :: ·) ih.1, ih.2⟩
    · simp [hc, spaces]

theorem takeWhile_spaces (k : Nat) {c : Char} (hc : c ≠ ' ') (v : Text) :
    ((spaces k ++ c :: v).takeWhile (· = ' ')).length = k := by
  induction k with
  | zero => simp [spaces, hc]
  | succ k ih =>
    simp only [spaces, List.replicate_succ, List.cons_append, List.takeWhile_cons, decide_true,
      ite_true, List.length_cons] at ih ⊢
    rw [ih]

theorem drop_spaces (k : Nat) (v : Text) (n : Nat) : (spaces k ++ v).drop (k + n) = v.drop n := by
  rw [List.drop_append]
  simp [spaces]

theorem drop_spaces_all (k : Nat) (v : Text) : (spaces k ++ v).drop k = v := drop_spaces k v 0

/-- **A doc line is an example exactly when its text, after any spaces, begins with `ex:`**
(program.doc-examples), and the expression's text is what follows, up to any annotation. -/
theorem example_line_iff {w e : Text} {k : Nat} : example? w = some (true, k, e) ↔
    ∃ n v, w = spaces n ++ (text% "ex:") ++ v ∧ k = n + 3 ∧ e = unmarked v := by
  constructor
  · intro h
    unfold example? at h
    simp only at h
    split at h
    · rename_i hp
      obtain ⟨v, hv⟩ := List.isPrefixOf_iff_prefix.1 hp
      cases h
      refine ⟨_, v, ?_, rfl, ?_⟩
      · rw [List.append_assoc, hv]
        exact (spaces_split w).1
      · rw [← List.drop_drop, ← hv]
        rfl
    · split at h <;> cases h
  · rintro ⟨n, v, rfl, rfl, rfl⟩
    unfold example?
    rw [List.append_assoc]
    simp only [show (text% "ex:") ++ v = 'e' :: 'x' :: ':' :: v from rfl,
      takeWhile_spaces n (by decide : 'e' ≠ ' '), drop_spaces, drop_spaces_all]
    rfl

/-- **A doc line is a property exactly when its text, after any spaces, begins with `prop:`**
(tests.prop-lines), and the property's text is what follows, up to any annotation. -/
theorem prop_line_iff {w e : Text} {k : Nat} : example? w = some (false, k, e) ↔
    ∃ n v, w = spaces n ++ (text% "prop:") ++ v ∧ k = n + 5 ∧ e = unmarked v := by
  constructor
  · intro h
    unfold example? at h
    simp only at h
    split at h
    · cases h
    · split at h
      · rename_i hp
        obtain ⟨v, hv⟩ := List.isPrefixOf_iff_prefix.1 hp
        cases h
        refine ⟨_, v, ?_, rfl, ?_⟩
        · rw [List.append_assoc, hv]
          exact (spaces_split w).1
        · rw [← List.drop_drop, ← hv]
          rfl
      · cases h
  · rintro ⟨n, v, rfl, rfl, rfl⟩
    unfold example?
    rw [List.append_assoc]
    simp only [show (text% "prop:") ++ v = 'p' :: 'r' :: 'o' :: 'p' :: ':' :: v from rfl,
      takeWhile_spaces n (by decide : 'p' ≠ ' '), drop_spaces, drop_spaces_all]
    rfl

/-! ## The form of a property -/

/-- Where E0332 is: at the whole expression, or at one of its parameters, counted from 0. -/
inductive Misformed where
  | expression
  | parameter (i : Nat)
  deriving DecidableEq, Repr

/-- Whether a closure's parameter, in the tree form, is a pattern with its type written. One marked
`inout` is `(inout …)`, and one without a type is its pattern alone. -/
def typedValue : Sx → Bool
  | .list [.atom [':'], _, _] => true
  | _ => false

/-- The E0332 errors of a property (tests.property-form). -/
def misformed : Sx → List Misformed
  | .list [.atom tag, .list ps, _] =>
    if tag = (text% "closure") ∧ ps ≠ [] then
      (ps.zipIdx.filter (!typedValue ·.1)).map (.parameter ·.2)
    else [.expression]
  | _ => [.expression]

/-- **A property has no E0332 exactly when it is a closure literal with one parameter or more, each
a pattern with its type** (tests.property-form). Parentheses around the literal aren't in its tree,
so they change nothing.

Missing from tests.property-form: that a parameter's pattern can't fail, and that a property with
E0332 reports nothing else. -/
theorem misformed_nil_iff (e : Sx) : misformed e = [] ↔
    ∃ ps : List (Sx × Sx), ps ≠ [] ∧ ∃ body,
      e = .tagged "closure" [.list (ps.map fun p => .tagged ":" [p.1, p.2]), body] := by
  constructor
  · intro h
    unfold misformed at h
    split at h
    · rename_i tag ps body
      split at h
      · rename_i ht
        simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true',
          Bool.not_eq_false] at h
        have all : ∀ p ∈ ps, ∃ q : Sx × Sx, p = .tagged ":" [q.1, q.2] := by
          intro p hp
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          have := h (ps[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
          simp only at this
          generalize ps[i] = q at this
          unfold typedValue at this
          split at this
          · exact ⟨(_, _), rfl⟩
          · cases this
        obtain ⟨qs, rfl⟩ : ∃ qs : List (Sx × Sx), ps = qs.map fun p => .tagged ":" [p.1, p.2] := by
          clear h ht
          induction ps with
          | nil => exact ⟨[], rfl⟩
          | cons p ps ih =>
            obtain ⟨q, rfl⟩ := all p List.mem_cons_self
            obtain ⟨qs, rfl⟩ := ih fun p hp => all p (List.mem_cons_of_mem _ hp)
            exact ⟨q :: qs, rfl⟩
        exact ⟨qs, by simpa using ht.2, body, by rw [ht.1]; rfl⟩
      · cases h
    · cases h
  · rintro ⟨ps, hne, body, rfl⟩
    simp only [Sx.tagged, misformed]
    rw [ite_eq_left ⟨rfl, by simpa using hne⟩]
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false]
    intro x hx
    obtain ⟨q, _, hq⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hx)
    rw [← hq]
    rfl

/-- The E0332 errors of a doc line that holds a property which parses. -/
def propErrors (w : Text) : Option (List Misformed) :=
  match docLine w with
  | .list [.atom ['p', 'r', 'o', 'p'], e] => some (misformed e)
  | _ => none

/-- Properties with typed parameters, a pattern among them, and in parentheses. -/
example : propErrors (text% " prop: |xs: List<i64>| xs.len() >= 0") = some []
    ∧ propErrors (text% "prop: |(a, b): (i64, str), n: u8| a > n //~ PASS") = some []
    ∧ propErrors (text% " prop:(|n: i64| n < 5)") = some [] := by decide +kernel

/-- A property that is no closure or takes nothing, and one whose first and last parameters are
marked `inout` and untyped. -/
example : propErrors (text% " prop: 1 < 2") = some [.expression]
    ∧ propErrors (text% " prop: || true") = some [.expression]
    ∧ propErrors (text% " prop: |inout a: i64, b: i64, c| true")
      = some [.parameter 0, .parameter 2] := by decide +kernel

/-- A property that isn't an expression is a syntax error, at its place in the file, and its line is
no `prop` in the tree form (tests.prop-lines). -/
example : propErrors (text% " prop: |n: i64|") = none
    ∧ (match parseFile (text% "/// prop: |n i64| true\nfn f() {}") with
      | .error e => some (e.code, e.offset)
      | .tree _ => none) = some ("E0100", 13) := by decide +kernel

end Stilt.Programs
