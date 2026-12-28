import Stilt.Unreachable.Plain

/-!
# Steps for the arm under test

An arm can never match when its pattern matches no value that the earlier arms leave
(patterns.unreachable-arms). The steps of the usefulness algorithm (patterns.algorithm) take the
arm's own row apart beside the earlier rows, and must keep every value that it matches: where
`Stilt.Exhaustive` proves that a row of a specialized matrix that matches comes from a row that
matches, this proves the converse, that a plain pattern that matches a value gives a row that
matches its parts (`SpecFull`). Values of tuple types and of record types are both records of the
model, so a step for one asks that the arm has no pattern of the other at that place.
-/

namespace Stilt

/-! ## Literals -/

/-- A literal of an integer type or `str`, whose constructors no type lists. -/
inductive Lit where
  | int (n : Int)
  | str (s : String)
  deriving DecidableEq

def Lit.value : Lit → Value
  | .int n => .int n
  | .str s => .str s

/-- The rows that match a literal. -/
def litRow (l : Lit) : Spec
  | .wild, rest | .bind _, rest => [rest]
  | .int n, rest => if l = .int n then [rest] else []
  | .str s, rest => if l = .str s then [rest] else []
  | .or p q, rest => litRow l p rest ++ litRow l q rest
  | _, _ => []

/-- The literals that a pattern matches at its outermost, its alternatives' among them. -/
def Pattern.lits : Pattern → List Lit
  | .int n => [.int n]
  | .str s => [.str s]
  | .or p q => p.lits ++ q.lits
  | _ => []

/-- The first column is of no use: every row, without its first pattern. -/
def restRow : Spec := fun _ rest => [rest]

theorem litRow_sound (l : Lit) : SpecSound (litRow l) l.value []
  | .wild, _, _, _, h, hm | .bind _, _, _, _, h, hm => by
    simp only [litRow, List.mem_singleton] at h
    subst h
    exact ⟨rfl, hm⟩
  | .int _, _, _, _, h, hm | .str _, _, _, _, h, hm => by
    simp only [litRow] at h
    split at h
    · rename_i hl
      simp only [List.mem_singleton] at h
      subst h hl
      exact ⟨by simp [Lit.value, Pattern.matchOn], hm⟩
    · exact nomatch h
  | .or p q, rest, row, vs, h, hm => by
    simp only [litRow, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨a, b⟩ := litRow_sound l p rest row vs h hm
      exact ⟨Pattern.or_isSome.2 (.inl a), b⟩
    · obtain ⟨a, b⟩ := litRow_sound l q rest row vs h hm
      exact ⟨Pattern.or_isSome.2 (.inr a), b⟩
  | .bool _, _, _, _, h, _ | .unit, _, _, _, h, _ | .const _ _, _, _, _, h, _
  | .tuple _, _, _, _, h, _ | .record _ _, _, _, _, h, _ | .variant _ _ _, _, _, _, h, _
  | .list _ _, _, _, _, h, _ => by
    simp [litRow] at h

/-! ## Rows that keep every value -/

/-- Of patterns with `G`, `f` keeps what a plain one matches of the value `v`, whose parts are
`ws`: a pattern that matches `v`, before patterns that match the rest of a vector, gives a plain
row that matches the parts and the rest. -/
def SpecFull (G : Pattern → Prop) (f : Spec) (v : Value) (ws : List Value) : Prop :=
  ∀ p rest vs, G p → p.plain = true → patternsPlain rest = true → (p.matchOn v).isSome = true →
    RowMatches rest vs → ∃ row ∈ f p rest, patternsPlain row = true ∧ RowMatches row (ws ++ vs)

/-- A plain row that matches a vector which starts with `v` gives one of the specialized matrix
that matches the vector with the parts of `v` in its place. -/
theorem SpecFull.lift {G : Pattern → Prop} {f : Spec} {v : Value} {ws : List Value}
    (h : SpecFull G f v ws) {Q : Rows} (hG : ∀ p rest, p :: rest ∈ Q → G p) {vs : List Value} : (∃ row ∈ Q, patternsPlain row = true ∧ RowMatches row (v :: vs)) →
      ∃ row ∈ specialize f Q, patternsPlain row = true ∧ RowMatches row (ws ++ vs) := by
  rintro ⟨row, hrow, hp, hm⟩
  cases row with
  | nil => simp [RowMatches, matchOnAll] at hm
  | cons p rest =>
    obtain ⟨h₁, h₂⟩ := rowMatches_cons.1 hm
    simp only [patternsPlain, Bool.and_eq_true] at hp
    obtain ⟨row', hr, hp', hm'⟩ := h p rest vs (hG p rest hrow) hp.1 hp.2 h₁ h₂
    exact ⟨row', List.mem_flatMap.2 ⟨p :: rest, hrow, hr⟩, hp', hm'⟩

theorem or_full {f : Spec} {v : Value} {ws : List Value} {p q : Pattern}
    {rest : List Pattern} {vs : List Value} (hf : f (.or p q) rest = f p rest ++ f q rest)
    (hp : p.plain = true → (p.matchOn v).isSome = true →
      ∃ row ∈ f p rest, patternsPlain row = true ∧ RowMatches row (ws ++ vs))
    (hq : q.plain = true → (q.matchOn v).isSome = true →
      ∃ row ∈ f q rest, patternsPlain row = true ∧ RowMatches row (ws ++ vs))
    (h : (Pattern.or p q).plain = true) (hm : ((Pattern.or p q).matchOn v).isSome = true) :
    ∃ row ∈ f (.or p q) rest, patternsPlain row = true ∧ RowMatches row (ws ++ vs) := by
  simp only [Pattern.plain, Bool.and_eq_true] at h
  rw [hf]
  rcases Pattern.or_isSome.1 hm with hm | hm
  · obtain ⟨row, hr, h'⟩ := hp h.1 hm
    exact ⟨row, List.mem_append_left _ hr, h'⟩
  · obtain ⟨row, hr, h'⟩ := hq h.2 hm
    exact ⟨row, List.mem_append_right _ hr, h'⟩

theorem patternsPlain_append {ps qs : List Pattern} :
    patternsPlain (ps ++ qs) = (patternsPlain ps && patternsPlain qs) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [patternsPlain, ih, Bool.and_assoc]

theorem patternsPlain_wilds (n : Nat) : patternsPlain (List.replicate n .wild) = true := by
  rw [patternsPlain_iff]
  intro p hp
  rw [List.eq_of_mem_replicate hp]
  rfl

theorem wilds_full {ws vs : List Value} {rest : List Pattern} (hr : patternsPlain rest = true)
    (hm : RowMatches rest vs) :
    patternsPlain (List.replicate ws.length .wild ++ rest) = true ∧
      RowMatches (List.replicate ws.length .wild ++ rest) (ws ++ vs) :=
  ⟨by rw [patternsPlain_append, patternsPlain_wilds, hr]; rfl,
    (rowMatches_append rest vs (by simp)).2 ⟨rowMatches_wilds ws, hm⟩⟩

theorem RowMatches.length : ∀ {ps : List Pattern} {vs : List Value}, RowMatches ps vs →
    ps.length = vs.length
  | [], [], _ => rfl
  | p :: ps, v :: vs, h => by simp [RowMatches.length (rowMatches_cons.1 h).2]
  | [], _ :: _, h | _ :: _, [], h => by simp [RowMatches, matchOnAll] at h

/-- Whatever the first pattern is, the rest of the row matches the rest of a vector. -/
theorem restRow_full (v : Value) : SpecFull (fun _ => True) restRow v [] :=
  fun _ rest _ _ _ hr _ hm => ⟨rest, List.mem_singleton_self _, hr, hm⟩

theorem boolRow_full (b : Bool) : SpecFull (fun _ => True) (boolRow b) (.bool b) []
  | .wild, rest, _, _, _, hr, _, hm | .bind _, rest, _, _, _, hr, _, hm =>
    ⟨rest, List.mem_singleton_self _, hr, hm⟩
  | .bool c, rest, _, _, _, hr, h, hm => by
    simp only [Pattern.matchOn] at h
    split at h
    · rename_i hc
      exact ⟨rest, by simp [boolRow, hc], hr, hm⟩
    · simp at h
  | .or p q, rest, vs, _, hp, hr, h, hm =>
    or_full rfl (fun hp h => boolRow_full b p rest vs trivial hp hr h hm)
      (fun hp h => boolRow_full b q rest vs trivial hp hr h hm) hp h
  | .int _, _, _, _, _, _, h, _ | .str _, _, _, _, _, _, h, _ | .unit, _, _, _, _, _, h, _
  | .tuple _, _, _, _, _, _, h, _ | .record _ _, _, _, _, _, _, h, _
  | .variant _ _ _, _, _, _, _, _, h, _ | .list _ _, _, _, _, _, _, h, _ => by
    simp [Pattern.matchOn] at h
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

theorem unitRow_full : SpecFull (fun _ => True) unitRow .unit []
  | .wild, rest, _, _, _, hr, _, hm | .bind _, rest, _, _, _, hr, _, hm
  | .unit, rest, _, _, _, hr, _, hm => ⟨rest, List.mem_singleton_self _, hr, hm⟩
  | .or p q, rest, vs, _, hp, hr, h, hm =>
    or_full rfl (fun hp h => unitRow_full p rest vs trivial hp hr h hm)
      (fun hp h => unitRow_full q rest vs trivial hp hr h hm) hp h
  | .int _, _, _, _, _, _, h, _ | .str _, _, _, _, _, _, h, _ | .bool _, _, _, _, _, _, h, _
  | .tuple _, _, _, _, _, _, h, _ | .record _ _, _, _, _, _, _, h, _
  | .variant _ _ _, _, _, _, _, _, h, _ | .list _ _, _, _, _, _, _, h, _ => by
    simp [Pattern.matchOn] at h
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

theorem litRow_full (l : Lit) : SpecFull (fun _ => True) (litRow l) l.value []
  | .wild, rest, _, _, _, hr, _, hm | .bind _, rest, _, _, _, hr, _, hm =>
    ⟨rest, List.mem_singleton_self _, hr, hm⟩
  | .int _, rest, _, _, _, hr, h, hm | .str _, rest, _, _, _, hr, h, hm => by
    cases l <;> simp only [Lit.value, Pattern.matchOn] at h <;> try simp at h
    exact ⟨rest, by simp [litRow, h], hr, hm⟩
  | .or p q, rest, vs, _, hp, hr, h, hm =>
    or_full rfl (fun hp h => litRow_full l p rest vs trivial hp hr h hm)
      (fun hp h => litRow_full l q rest vs trivial hp hr h hm) hp h
  | .unit, _, _, _, _, _, h, _ | .bool _, _, _, _, _, _, h, _
  | .tuple _, _, _, _, _, _, h, _ | .record _ _, _, _, _, _, _, h, _
  | .variant _ _ _, _, _, _, _, _, h, _ | .list _ _, _, _, _, _, _, h, _ => by
    cases l <;> simp [Lit.value, Pattern.matchOn] at h
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

/-- A pattern that doesn't write a literal at its outermost matches it only as it matches
anything, so the default matrix keeps its rest. -/
theorem defaultRow_full (l : Lit) : SpecFull (fun p => l ∉ p.lits) defaultRow l.value []
  | .wild, rest, _, _, _, hr, _, hm | .bind _, rest, _, _, _, hr, _, hm =>
    ⟨rest, List.mem_singleton_self _, hr, hm⟩
  | .int _, _, _, hl, _, _, h, _ | .str _, _, _, hl, _, _, h, _ => by
    cases l <;> simp only [Lit.value, Pattern.matchOn] at h <;> simp_all [Pattern.lits]
  | .or p q, rest, vs, hl, hp, hr, h, hm => by
    simp only [Pattern.lits, List.mem_append, not_or] at hl
    exact or_full rfl (fun hp h => defaultRow_full l p rest vs hl.1 hp hr h hm)
      (fun hp h => defaultRow_full l q rest vs hl.2 hp hr h hm) hp h
  | .unit, _, _, _, _, _, h, _ | .bool _, _, _, _, _, _, h, _
  | .tuple _, _, _, _, _, _, h, _ | .record _ _, _, _, _, _, _, h, _
  | .variant _ _ _, _, _, _, _, _, h, _ | .list _ _, _, _, _, _, _, h, _ => by
    cases l <;> simp [Lit.value, Pattern.matchOn] at h
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

/-! ## Constructors with parts -/

/-- No alternative of the pattern is a record pattern. -/
def Pattern.notRecord : Pattern → Bool
  | .or p q => p.notRecord && q.notRecord
  | .record _ _ => false
  | _ => true

/-- No alternative of the pattern is a tuple pattern. -/
def Pattern.notTuple : Pattern → Bool
  | .or p q => p.notTuple && q.notTuple
  | .tuple _ => false
  | _ => true

/-- The patterns of a value's parts, before those of the rest of a vector. -/
theorem parts_full {ps rest : List Pattern} {ws vs : List Value}
    (hp : patternsPlain ps = true) (hr : patternsPlain rest = true) (h : RowMatches ps ws)
    (hm : RowMatches rest vs) :
    patternsPlain (ps ++ rest) = true ∧ RowMatches (ps ++ rest) (ws ++ vs) :=
  ⟨by rw [patternsPlain_append, hp, hr]; rfl, (rowMatches_append _ _ h.length).2 ⟨h, hm⟩⟩

theorem tupleRow_full (ws : List Value) :
    SpecFull (fun p => p.notRecord = true) (tupleRow ws.length) (.tuple ws) ws
  | .wild, _, _, _, _, hr, _, hm | .bind _, _, _, _, _, hr, _, hm =>
    ⟨_, List.mem_singleton_self _, wilds_full hr hm⟩
  | .tuple ps, rest, vs, _, hp, hr, h, hm => by
    simp only [Value.tuple, Pattern.matchOn, positions, map_snd_positionsFrom] at h
    have h' : RowMatches ps ws := h
    exact ⟨ps ++ rest, by simp [tupleRow, h'.length],
      parts_full (by simpa only [Pattern.plain] using hp) hr h' hm⟩
  | .or p q, rest, vs, hn, hp, hr, h, hm => by
    simp only [Pattern.notRecord, Bool.and_eq_true] at hn
    exact or_full rfl (fun hp h => tupleRow_full ws p rest vs hn.1 hp hr h hm)
      (fun hp h => tupleRow_full ws q rest vs hn.2 hp hr h hm) hp h
  | .int _, _, _, _, _, _, h, _ | .str _, _, _, _, _, _, h, _ | .bool _, _, _, _, _, _, h, _
  | .unit, _, _, _, _, _, h, _ | .variant _ _ _, _, _, _, _, _, h, _
  | .list _ _, _, _, _, _, _, h, _ => by simp [Value.tuple, Pattern.matchOn] at h
  | .record _ _, _, _, hn, _, _, _, _ => by simp [Pattern.notRecord] at hn
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

theorem variantRow_full (T C : Name) (ws : List Value) :
    SpecFull (fun _ => True) (variantRow C ws.length) (.variant T C ws) ws
  | .wild, _, _, _, _, hr, _, hm | .bind _, _, _, _, _, hr, _, hm =>
    ⟨_, List.mem_singleton_self _, wilds_full hr hm⟩
  | .variant _ C' ps, rest, vs, _, hp, hr, h, hm => by
    simp only [Pattern.matchOn] at h
    split at h
    · rename_i hc
      have h' : RowMatches ps ws := h
      exact ⟨ps ++ rest, by simp [variantRow, h'.length, hc],
        parts_full (by simpa only [Pattern.plain] using hp) hr h' hm⟩
    · simp at h
  | .or p q, rest, vs, _, hp, hr, h, hm =>
    or_full rfl (fun hp h => variantRow_full T C ws p rest vs trivial hp hr h hm)
      (fun hp h => variantRow_full T C ws q rest vs trivial hp hr h hm) hp h
  | .int _, _, _, _, _, _, h, _ | .str _, _, _, _, _, _, h, _ | .bool _, _, _, _, _, _, h, _
  | .unit, _, _, _, _, _, h, _ | .tuple _, _, _, _, _, _, h, _ | .record _ _, _, _, _, _, _, h, _
  | .list _ _, _, _, _, _, _, h, _ => by simp [Pattern.matchOn] at h
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

/-! ## Records -/

/-- The fields that a record pattern matches are the record's, and its pattern for each matches
that field's value. -/
private theorem matchOnFields_inv {fields : List (Name × Value)} : ∀ {fps : List (Name × Pattern)},
    (matchOnFields fps fields).isSome = true →
      ∀ fp ∈ fps, ∃ v, fields.lookup fp.1 = some v ∧ (fp.2.matchOn v).isSome = true
  | [], _, _, h => nomatch h
  | (f, p) :: fps, h, fp, hfp => by
    simp only [matchOnFields] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i us us' hp hfs
        rcases List.mem_cons.1 hfp with rfl | hfp
        · exact ⟨v, hv, by simp [hp]⟩
        · exact matchOnFields_inv (by simp [hfs]) fp hfp
      · simp at h
    · simp at h

/-- Of fields with distinct names, each one's column matches its value. -/
private theorem columns_full {all : List (Name × Value)} {fps : List (Name × Pattern)}
    (hm : ∀ fp ∈ fps, ∃ v, all.lookup fp.1 = some v ∧ (fp.2.matchOn v).isSome = true) :
    ∀ fields : List (Name × Value), (∀ fv ∈ fields, all.lookup fv.1 = some fv.2) →
      RowMatches (fieldColumns (fields.map Prod.fst) fps) (fields.map Prod.snd)
  | [], _ => rfl
  | (f, v) :: fields, hall => by
    refine rowMatches_cons.2 ⟨?_, columns_full hm fields fun fv h =>
      hall fv (List.mem_cons_of_mem _ h)⟩
    show (((fps.lookup f).getD .wild).matchOn v).isSome = true
    cases hl : fps.lookup f with
    | none => rfl
    | some p =>
      obtain ⟨v', hv', h⟩ := hm (f, p) (mem_of_lookup hl)
      obtain rfl := Option.some.inj ((hall (f, v) List.mem_cons_self).symm.trans hv')
      exact h

private theorem columns_plain {names : List Name} {fps : List (Name × Pattern)}
    (hp : fieldPatternsPlain fps = true) : patternsPlain (fieldColumns names fps) = true := by
  rw [patternsPlain_iff]
  intro p h
  obtain ⟨f, -, rfl⟩ := List.mem_map.1 h
  cases hl : fps.lookup f with
  | none => rfl
  | some q => exact fieldPatternsPlain_iff.1 hp _ (mem_of_lookup hl)

theorem recordRow_full (R : Name) (fields : List (Name × Value))
    (hnd : (fields.map Prod.fst).Nodup) :
    SpecFull (fun p => p.notTuple = true) (recordRow (fields.map Prod.fst)) (.record R fields)
      (fields.map Prod.snd)
  | .wild, _, _, _, _, hr, _, hm | .bind _, _, _, _, _, hr, _, hm =>
    ⟨_, List.mem_singleton_self _, by
      simpa only [List.length_map] using wilds_full (ws := fields.map Prod.snd) hr hm⟩
  | .record _ fps, rest, vs, _, hp, hr, h, hm => by
    simp only [Pattern.plain, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [Pattern.matchOn] at h
    have hin := matchOnFields_inv h
    refine ⟨fieldColumns (fields.map Prod.fst) fps ++ rest, ?_,
      parts_full (columns_plain hp.2) hr
        (columns_full hin fields fun fv hfv => lookup_of_mem_nodup hnd hfv) hm⟩
    have hsub : ∀ f ∈ fps.map Prod.fst, f ∈ fields.map Prod.fst := fun f hf => by
      obtain ⟨fp, hfp, rfl⟩ := List.mem_map.1 hf
      obtain ⟨v, hv, -⟩ := hin fp hfp
      exact List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hv)
    rw [recordRow, ite_eq_left ⟨hp.1, hsub⟩]
    exact List.mem_singleton_self _
  | .or p q, rest, vs, hn, hp, hr, h, hm => by
    simp only [Pattern.notTuple, Bool.and_eq_true] at hn
    exact or_full rfl (fun hp h => recordRow_full R fields hnd p rest vs hn.1 hp hr h hm)
      (fun hp h => recordRow_full R fields hnd q rest vs hn.2 hp hr h hm) hp h
  | .int _, _, _, _, _, _, h, _ | .str _, _, _, _, _, _, h, _ | .bool _, _, _, _, _, _, h, _
  | .unit, _, _, _, _, _, h, _ | .variant _ _ _, _, _, _, _, _, h, _
  | .list _ _, _, _, _, _, _, h, _ => by simp [Pattern.matchOn] at h
  | .tuple _, _, _, hn, _, _, _, _ => by simp [Pattern.notTuple] at hn
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

end Stilt
