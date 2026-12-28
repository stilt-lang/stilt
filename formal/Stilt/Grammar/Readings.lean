import Stilt.Grammar.Docs

/-!
# The classes that tokens could have, before others follow

The class of a token can depend on those after it: a `$` before `..` begins a spread, and a
`without` before a `{` the limits of a function type. `readings` gives every way to read some
tokens, whatever comes after them. `classesFrom_mem_readings` says that it leaves none out, and
`classesFrom_cut` where a token of the parser is among those of the text.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The tokens written in a row: a doc comment isn't one, nor the end of the file, and a `>>` is
one, though the parser reads two halves. -/
def toksOf (us : List Seen) : List Tok :=
  us.filterMap fun u =>
    if isDoc u ∨ u.class_ = .secondHalf ∨ u.class_ = .endOfFile then none else some u.tok

/-- Whether the tokens after a `{` settle its class, whatever comes after them. -/
def settles : List Tok → Bool
  | [] | [.lower _] | [.punct .dollar] | [.punct .dollar, .lower _] => false
  | .punct .dollar :: .punct .lparen :: ts => !(afterClose 1 ts).isEmpty
  | _ => true

/-- The classes that a token could have before the tokens `ts`, when others may follow them. -/
def couldBe (u : Seen) (ts : List Tok) : List Class :=
  match u.tok with
  | .lower w =>
    if ts.isEmpty then
      [[], [.punct .colon], [.punct .lbrace], [.punct .dot]].map (lowerClass w)
    else [u.class_]
  | .upper _ => if ts.isEmpty then [.upper, .upperColon] else [u.class_]
  | .punct .dollar =>
    if ts.isEmpty ∧ u.class_ ≠ .punct .dollar then [.spliceDollar, .spreadDollar] else [u.class_]
  | .punct .lbrace =>
    if settles ts then [u.class_] else [.punct .lbrace, .recordBrace, .nameBrace]
  | _ => [u.class_]

/-- The ways to read some tokens, when others may follow them. -/
def readings : List Seen → List (List Seen)
  | [] => [[]]
  | u :: us =>
    (couldBe u (toksOf us)).flatMap fun c => (readings us).map ({ u with class_ := c } :: ·)

/-! ## What follows a token -/

theorem afterClose_append {ts r : List Tok} {d : Nat} (h : afterClose d ts ≠ []) :
    afterClose d (ts ++ r) = afterClose d ts ++ r := by
  induction ts generalizing d with
  | nil => cases d <;> simp [afterClose] at h
  | cons t ts ih =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [List.cons_append, afterClose] at h ⊢
      split
      · split
        · exact ih (by simp_all)
        · split
          · exact ih (by simp_all)
          · exact ih (by simp_all)
      · exact ih (by simp_all)

theorem braceName_append {ts : List Tok} (r : List Tok) (h : ts ≠ []) :
    braceName (ts ++ r) = braceName ts := by
  cases ts with
  | nil => exact absurd rfl h
  | cons t ts =>
    simp only [List.cons_append]
    unfold braceName
    split <;> simp_all

theorem settles_spec {ts : List Tok} (r : List Tok) (h : settles ts) :
    braceClass (ts ++ r) = braceClass ts := by
  have dollar : ∀ ts, settles (.punct .dollar :: ts) →
      braceClass (.punct .dollar :: (ts ++ r)) = braceClass (.punct .dollar :: ts) := by
    intro ts h
    cases ts with
    | nil => cases h
    | cons t ts =>
      cases t with
      | lower w =>
        cases ts with
        | nil => cases h
        | cons t ts => exact braceName_append (ts := t :: ts) r (by simp)
      | punct p =>
        by_cases hp : p = .lparen
        · subst hp
          have hne : afterClose 1 ts ≠ [] := by simpa [settles] using h
          simp only [List.cons_append, braceClass]
          rw [afterClose_append hne, braceName_append r hne]
        · cases p <;> first | exact absurd rfl hp | rfl
      | _ => rfl
  cases ts with
  | nil => cases h
  | cons t ts =>
    cases t with
    | lower w =>
      cases ts with
      | nil => cases h
      | cons t ts => exact braceName_append (ts := t :: ts) r (by simp)
    | punct p =>
      by_cases hp : p = .dollar
      · subst hp; exact dollar ts h
      · cases p <;> first | exact absurd rfl hp | rfl
    | _ => rfl

theorem braceClass_mem (ts : List Tok) :
    braceClass ts ∈ [Class.punct .lbrace, .recordBrace, .nameBrace] := by
  have name : ∀ ts, braceName ts ∈ [Class.punct .lbrace, .recordBrace, .nameBrace] := by
    intro ts
    unfold braceName
    split <;> simp
  unfold braceClass
  split <;> first | exact name _ | simp

/-- A token has one class, or the two of `>>`, and none is a doc comment's or the end's. -/
theorem classes_cases (quoted : Bool) (t : Tok) (ts : List Tok) :
    (∃ c, classes quoted t ts = [c] ∧ c ∉ [Class.secondHalf, .endOfFile, .doc, .strayDoc])
      ∨ t = .punct .shr := by
  have brace : braceClass ts ∉ [Class.secondHalf, .endOfFile, .doc, .strayDoc] := by
    have := braceClass_mem ts
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> simp [h]
  have lower : ∀ w, lowerClass w ts ∉ [Class.secondHalf, .endOfFile, .doc, .strayDoc] := by
    intro w
    unfold lowerClass
    cases Contextual.ofText? w <;> simp only <;> repeat' split
    all_goals simp
  cases t with
  | lower w => exact .inl ⟨_, rfl, lower w⟩
  | upper w => refine .inl ⟨_, rfl, ?_⟩; split <;> simp
  | punct p =>
    cases p with
    | shr => exact .inr rfl
    | lbrace => exact .inl ⟨_, rfl, brace⟩
    | dollar =>
      refine .inl ⟨_, rfl, ?_⟩
      unfold dollarClass
      repeat' split
      all_goals simp
    | _ => exact .inl ⟨_, rfl, by simp⟩
  | _ => exact .inl ⟨_, rfl, by simp⟩

theorem lowerClass_mem (w : Text) (ts : List Tok) :
    lowerClass w ts ∈ [[], [.punct .colon], [.punct .lbrace], [.punct .dot]].map (lowerClass w) := by
  by_cases h₁ : ts.head? = some (.punct .colon)
  · have : lowerClass w ts = lowerClass w [.punct .colon] := by simp [lowerClass, h₁]
    simp [this]
  · by_cases h₂ : ts.head? = some (.punct .lbrace)
    · have : lowerClass w ts = lowerClass w [.punct .lbrace] := by simp [lowerClass, h₂]
      simp [this]
    · by_cases h₃ : ts.head? = some (.punct .dot)
      · have : lowerClass w ts = lowerClass w [.punct .dot] := by simp [lowerClass, h₃]
        simp [this]
      · have : lowerClass w ts = lowerClass w [] := by simp [lowerClass, h₁, h₂, h₃]
        simp [this]

/-- Whatever follows the tokens `ts`, the class of a token before them is one that it could have. -/
theorem mem_couldBe {quoted : Bool} {u : Seen} {ts : List Tok} {c : Class} (r r' : List Tok)
    (h : classes quoted u.tok (ts ++ r) = [u.class_])
    (h' : classes quoted u.tok (ts ++ r') = [c]) : c ∈ couldBe u ts := by
  have same : classes quoted u.tok (ts ++ r) = classes quoted u.tok (ts ++ r') → c = u.class_ := by
    intro he
    rw [h, h'] at he
    simpa using he.symm
  have next : ∀ {ts : List Tok}, ts ≠ [] → (ts ++ r).head? = (ts ++ r').head? := by
    intro ts hne
    cases ts with
    | nil => exact absurd rfl hne
    | cons t ts => rfl
  unfold couldBe
  cases ht : u.tok with
  | lower w =>
    simp only [ht, classes, List.cons.injEq, and_true] at h h' ⊢
    split
    · exact h' ▸ lowerClass_mem w _
    · rename_i hne
      have hne : ts ≠ [] := by simpa using hne
      rw [← h, ← h']
      simp [lowerClass, next hne]
  | upper w =>
    simp only [ht, classes, List.cons.injEq, and_true] at h h' ⊢
    split
    · rw [← h']
      split <;> simp
    · rename_i hne
      have hne : ts ≠ [] := by simpa using hne
      rw [← h, ← h']
      simp [next hne]
  | punct p =>
    by_cases hd : p = .dollar
    · subst hd
      simp only [ht, classes, List.cons.injEq, and_true] at h h' ⊢
      split
      · rename_i hq
        cases quoted with
        | false => simp [dollarClass, ← h] at hq
        | true =>
          rw [← h']
          simp only [dollarClass, ite_true]
          split <;> simp
      · rename_i hq
        cases quoted with
        | false => simp [dollarClass, ← h, ← h']
        | true =>
          have hne : ts ≠ [] := by
            intro he
            refine hq ⟨by simp [he], ?_⟩
            rw [← h]
            simp only [dollarClass, ite_true]
            split <;> simp
          rw [← h, ← h']
          simp [dollarClass, next hne]
    · by_cases hb : p = .lbrace
      · subst hb
        simp only [ht, classes, List.cons.injEq, and_true] at h h' ⊢
        split
        · rename_i hs
          rw [← h, ← h', settles_spec r hs, settles_spec r' hs]
          exact List.mem_singleton_self _
        · exact h' ▸ braceClass_mem _
      · have : c = u.class_ := same (by rw [ht]; cases p <;> first | rfl | contradiction)
        subst this
        cases p <;> first | exact List.mem_singleton_self _ | contradiction
  | _ => exact List.mem_singleton.2 (same (by rw [ht]; rfl))

/-- A token whose class is one that it could have, whatever comes after it. -/
def Own (u : Seen) : Prop := ∀ ts, u.class_ ∈ couldBe u ts

theorem own_of_classes {quoted : Bool} {u : Seen} {ts : List Tok}
    (h : classes quoted u.tok ts = [u.class_]) : Own u := by
  intro ts'
  -- Before `ts'`, the class is the one that `ts` gives, or one of all.
  have hnil : u.class_ ∈ couldBe u [] := mem_couldBe ts ts h h
  unfold couldBe at hnil ⊢
  cases ht : u.tok with
  | lower w => rw [ht] at hnil; simp only at hnil ⊢; split <;> simp_all
  | upper w => rw [ht] at hnil; simp only at hnil ⊢; split <;> simp_all
  | punct p =>
    rw [ht] at hnil
    cases p with
    | dollar => simp only at hnil ⊢; split <;> simp_all
    | lbrace => simp only at hnil ⊢; split <;> simp_all [settles]
    | _ => simp
  | _ => simp

theorem readings_self {us : List Seen} (h : ∀ u ∈ us, Own u) : us ∈ readings us := by
  induction us with
  | nil => exact List.mem_singleton_self _
  | cons u us ih =>
    simp only [readings, List.mem_flatMap, List.mem_map]
    exact ⟨u.class_, h u List.mem_cons_self _, us,
      ih fun v hv => h v (List.mem_cons_of_mem _ hv), rfl⟩

theorem own_of_classify {eof : Nat × Nat} {ts : List Placed} {u : Seen}
    (h : u ∈ classify eof ts) : Own u := by
  have from_ : ∀ (ts : List Placed) (before : List Tok) (qs : List Bool),
      ∀ u ∈ classifyFrom before qs ts, Own u := by
    intro ts
    induction ts with
    | nil => intro _ _ u h; cases h
    | cons t ts ih =>
      intro before qs u h
      simp only [classifyFrom, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · rcases classes_cases (qs.head? = some true) t.tok (ts.map (·.tok)) with ⟨c', hc', _⟩ | he
        · rw [hc', List.mem_singleton] at hc
          subst hc
          exact own_of_classes hc'
        · intro ts
          simp [couldBe, he]
      · exact ih _ _ u h
  rcases List.mem_append.1 h with h | h
  · exact from_ ts _ _ u h
  · rw [List.mem_singleton] at h
    subst h
    intro ts
    exact List.mem_singleton_self _

/-! ## The readings of a text -/

/-- The tokens `ts` as the parser reads them when the tokens `next` follow. -/
def classesFrom : (before : List Tok) → (qs : List Bool) → List Placed → (next : List Tok) →
    List Seen
  | _, _, [], _ => []
  | before, qs, t :: ts, next =>
    (classes (qs.head? = some true) t.tok (ts.map (·.tok) ++ next)).map
        (fun c => { class_ := c, tok := t.tok, offset := t.offset, line := t.line })
      ++ classesFrom (t.tok :: before.take 1) (quotes before t.tok qs) ts next

theorem classifyFrom_append (ts : List Placed) : ∀ (before : List Tok) (qs : List Bool),
    ∃ b q, ∀ ts', classifyFrom before qs (ts ++ ts')
      = classesFrom before qs ts (ts'.map (·.tok)) ++ classifyFrom b q ts' := by
  induction ts with
  | nil => exact fun before qs => ⟨before, qs, fun _ => rfl⟩
  | cons t ts ih =>
    intro before qs
    obtain ⟨b, q, h⟩ := ih (t.tok :: before.take 1) (quotes before t.tok qs)
    exact ⟨b, q, fun ts' => by
      simp [classifyFrom, classesFrom, h, List.map_append, List.append_assoc]⟩

theorem classifyFrom_eq (before : List Tok) (qs : List Bool) (ts : List Placed) :
    classifyFrom before qs ts = classesFrom before qs ts [] := by
  induction ts generalizing before qs with
  | nil => rfl
  | cons t ts ih => simp [classifyFrom, classesFrom, ih]

theorem toksOf_classesFrom (ts : List Placed) (next : List Tok) : ∀ (before : List Tok)
    (qs : List Bool), toksOf (classesFrom before qs ts next) = ts.map (·.tok) := by
  induction ts with
  | nil => exact fun _ _ => rfl
  | cons t ts ih =>
    intro before qs
    have ih := ih (t.tok :: before.take 1) (quotes before t.tok qs)
    simp only [toksOf] at ih
    simp only [toksOf, classesFrom, List.filterMap_append, ih, List.map_cons]
    rcases classes_cases (qs.head? = some true) t.tok (ts.map (·.tok) ++ next) with ⟨c, hc, h⟩ | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp [hc, h, isDoc]
    · simp [h, classes, isDoc]

/-- Whatever follows some tokens, they are read in one of their `readings`. -/
theorem classesFrom_mem_readings (ts : List Placed) (next next' : List Tok) :
    ∀ (before : List Tok) (qs : List Bool),
      classesFrom before qs ts next' ∈ readings (classesFrom before qs ts next) := by
  induction ts with
  | nil => exact fun _ _ => List.mem_singleton_self _
  | cons t ts ih =>
    intro before qs
    have ih := ih (t.tok :: before.take 1) (quotes before t.tok qs)
    simp only [classesFrom]
    rcases classes_cases (qs.head? = some true) t.tok (ts.map (·.tok) ++ next) with ⟨c, hc, h⟩ | h
    · have hn : t.tok ≠ .punct .shr := by
        intro he
        rw [he] at hc
        simp [classes] at hc
      rcases classes_cases (qs.head? = some true) t.tok (ts.map (·.tok) ++ next')
        with ⟨c', hc', _⟩ | h
      · simp only [hc, hc', List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          readings, List.mem_flatMap, List.mem_map, toksOf_classesFrom]
        exact ⟨c', mem_couldBe next next' hc hc', _, ih, rfl⟩
      · exact absurd h hn
    · rw [h] at ih
      simp only [h, classes, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        readings, List.mem_flatMap, List.mem_map]
      exact ⟨_, List.mem_singleton_self _, _, ⟨_, List.mem_singleton_self _, _, ih, rfl⟩, rfl⟩

/-- The second half of a `>>` changes no reading of what comes before it. -/
theorem readings_half {s : Seen} (hc : s.class_ = .secondHalf) (ht : s.tok = .punct .shr) :
    ∀ {us vs : List Seen}, vs ∈ readings (us ++ [s]) → ∃ vs' ∈ readings us, vs = vs' ++ [s] := by
  have htoks : ∀ us, toksOf (us ++ [s]) = toksOf us := by simp [toksOf, hc]
  intro us
  induction us with
  | nil =>
    intro vs h
    have hcb : couldBe s (toksOf []) = [s.class_] := by simp [couldBe, ht]
    simp only [List.nil_append, readings, hcb, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at h
    exact ⟨[], List.mem_singleton_self _, h⟩
  | cons u us ih =>
    intro vs h
    simp only [List.cons_append, readings, htoks, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, ws, hws, rfl⟩ := h
    obtain ⟨ws', hws', rfl⟩ := ih hws
    refine ⟨{ u with class_ := c } :: ws', ?_, rfl⟩
    simp only [readings, List.mem_flatMap, List.mem_map]
    exact ⟨c, hc, ws', hws', rfl⟩

/-- Each token that the parser reads comes from one of the text, and those up to it from the text up
to that one, but for the second half of a `>>`. -/
theorem classesFrom_cut {next : List Tok} {u : Seen} {r : List Seen} : ∀ {ts : List Placed}
    {before : List Tok} {qs : List Bool} {us : List Seen},
    classesFrom before qs ts next = us ++ u :: r → ∃ pre t rest half, ts = pre ++ t :: rest
      ∧ u.tok = t.tok ∧ u.offset = t.offset
      ∧ classesFrom before qs (pre ++ [t]) (rest.map (·.tok) ++ next) = us ++ u :: half
      ∧ (half = [] ∨ ∃ s, half = [s] ∧ s.class_ = .secondHalf ∧ s.tok = .punct .shr) := by
  intro ts
  induction ts with
  | nil =>
    intro before qs us h
    simp [classesFrom] at h
  | cons t ts ih =>
    intro before qs us h
    -- A token after the first is one of the rest.
    have later : ∀ {vs us' : List Seen}, us = vs ++ us' →
        (classes (qs.head? = some true) t.tok (ts.map (·.tok) ++ next)).map
          (fun c => ({ class_ := c, tok := t.tok, offset := t.offset, line := t.line } : Seen)) = vs →
        classesFrom (t.tok :: before.take 1) (quotes before t.tok qs) ts next = us' ++ u :: r →
        ∃ pre t' rest half, t :: ts = pre ++ t' :: rest ∧ u.tok = t'.tok ∧ u.offset = t'.offset
          ∧ classesFrom before qs (pre ++ [t']) (rest.map (·.tok) ++ next) = us ++ u :: half
          ∧ (half = [] ∨ ∃ s, half = [s] ∧ s.class_ = .secondHalf ∧ s.tok = .punct .shr) := by
      intro vs us' hu hv hr
      obtain ⟨pre, t', rest, half, rfl, h₁, h₂, h₃, h₄⟩ := ih hr
      refine ⟨t :: pre, t', rest, half, rfl, h₁, h₂, ?_, h₄⟩
      simp only [List.cons_append, classesFrom, h₃]
      rw [hu, ← hv]
      simp
    simp only [classesFrom] at h
    rcases classes_cases (qs.head? = some true) t.tok (ts.map (·.tok) ++ next) with ⟨c, hc, _⟩ | ht
    · rw [hc] at h
      cases us with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨[], t, ts, [], rfl, rfl, rfl, by simp [classesFrom, hc], .inl rfl⟩
      | cons v us =>
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact later (vs := [_]) rfl (by rw [hc]; rfl) h
    · have hc : classes (qs.head? = some true) t.tok (ts.map (·.tok) ++ next)
          = [.firstHalf, .secondHalf] := by rw [ht]; rfl
      rw [hc] at h
      match us, h with
      | [], h =>
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨[], t, ts,
          [{ class_ := .secondHalf, tok := t.tok, offset := t.offset, line := t.line }], rfl, rfl,
          rfl, by simp [classesFrom, hc],
          .inr ⟨_, rfl, rfl, ht⟩⟩
      | [v], h =>
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq] at h
        obtain ⟨rfl, rfl, _⟩ := h
        exact ⟨[], t, ts, [], rfl, rfl, rfl, by simp [classesFrom, hc], .inl rfl⟩
      | v :: w :: us, h =>
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.cons.injEq] at h
        obtain ⟨rfl, rfl, h⟩ := h
        exact later (vs := [_, _]) rfl (by rw [hc]; rfl) h

end Stilt.Grammar
