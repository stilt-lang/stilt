import Stilt.Grammar.PartLaws
import Stilt.Grammar.Unclosed
import Stilt.Grammar.Ways

/-!
# A bracket left open breaks at the next declaration

A part is read alone as a file (syntax.parts). When a declaration leaves a bracket open,
the parser goes on into the next one, and `breaks_at_next` says that its error comes at
the first two tokens of that one or before. So reading resumes there (errors.resuming),
and the mistake has one error.
-/

namespace Stilt.Grammar

open Stilt.Lexical Stilt.Recovery

/-! ## The readings of a token have its plain class -/

theorem lowerClass_plain (w : Text) (ts : List Tok) : (lowerClass w ts).plain = .lower := by
  unfold lowerClass
  dsimp only
  repeat' split
  all_goals rfl

theorem couldBe_plain {u : Seen} (h : Own u) {ts : List Tok} {c : Class}
    (hc : c ∈ couldBe u ts) : c.plain = u.class_.plain := by
  have h₀ := h []
  unfold couldBe at h₀ hc
  cases ht : u.tok with
  | lower w =>
    rw [ht] at h₀ hc
    simp only [List.isEmpty_nil, ite_true, List.mem_map] at h₀
    obtain ⟨_, _, h₀⟩ := h₀
    simp only at hc
    split at hc
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
      rw [← h₀, lowerClass_plain, lowerClass_plain]
    · rw [List.mem_singleton.1 hc]
  | upper w =>
    rw [ht] at h₀ hc
    simp only [List.isEmpty_nil, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h₀
    simp only at hc
    split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases h₀ with h₀ | h₀ <;> rcases hc with rfl | rfl <;> rw [h₀] <;> rfl
    · rw [List.mem_singleton.1 hc]
  | punct p =>
    rw [ht] at h₀ hc
    cases p with
    | dollar =>
      simp only at h₀ hc
      split at hc
      · rename_i hd
        simp only [List.isEmpty_nil, hd.2, ne_eq, not_false_eq_true, and_self, ite_true,
          List.mem_cons, List.not_mem_nil, or_false] at h₀ hc
        rcases h₀ with h₀ | h₀ <;> rcases hc with rfl | rfl <;> rw [h₀] <;> rfl
      · rw [List.mem_singleton.1 hc]
    | lbrace =>
      simp only [settles, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
        or_false] at h₀
      simp only at hc
      split at hc
      · rw [List.mem_singleton.1 hc]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases h₀ with h₀ | h₀ | h₀ <;> rcases hc with rfl | rfl | rfl <;> rw [h₀] <;> rfl
    | _ => rw [List.mem_singleton.1 hc]
  | _ => rw [ht] at hc; rw [List.mem_singleton.1 hc]

theorem readings_kinds : ∀ {us vs : List Seen}, (∀ u ∈ us, Own u) → vs ∈ readings us →
    kinds vs = kinds us := by
  intro us
  induction us with
  | nil => intro vs _ h; rw [List.mem_singleton.1 h]
  | cons u us ih =>
    intro vs ho h
    simp only [readings, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, ws, hw, rfl⟩ := h
    have h₁ := couldBe_plain (ho u List.mem_cons_self) hc
    have h₂ := ih (fun v hv => ho v (List.mem_cons_of_mem _ hv)) hw
    simp only [kinds, List.map_cons, h₁] at h₂ ⊢
    rw [h₂]

/-! ## The place of the error -/

theorem program_of {n : Name} {us : List Seen} {f : Forest Term Name Seen}
    (h : IsTree n us f ∧ Settled n f) : grammar.Program Seen.index n us f :=
  (Grammar.parse_eq_tree sound).1 (parseAs_eq_tree.2 h)

/-- The tokens before an error go on to a program, but for what the tokens after them say of their
classes. -/
theorem before_error {n : Name} {us r : List Seen} (ho : ∀ u ∈ us, Own u)
    (h : parseTokens n us = .error r) :
    ∃ xs ys ws f, us = xs ++ r ∧ kinds ys = kinds xs
      ∧ grammar.Program Seen.index n (ys ++ ws) f := by
  unfold parseTokens at h
  split at h
  · cases h
  rename_i start he
  simp only [Grammar.Answer.error.injEq] at h
  obtain ⟨xs, rfl⟩ := Grammar.parse_suffix sound he
  have hxs : (xs ++ start).take ((xs ++ start).length - start.length) = xs := by simp
  rw [hxs] at h
  obtain ⟨ws, hw, hgo, _⟩ := firstError_spec (n := n) (us := start) (vs := xs)
  rw [h] at hw
  rcases hgo with rfl | hgo
  · obtain ⟨v, f, hf⟩ := parseAs_viable he
    exact ⟨xs, xs, v, f, by rw [hw]; rfl, rfl, program_of hf⟩
  · obtain ⟨vs, hv, v, f, hf⟩ := goesOnTo_spec hgo
    refine ⟨xs ++ ws, vs, v, f, by rw [hw]; simp, readings_kinds (fun u hu => ho u ?_) hv,
      program_of hf⟩
    rw [hw]
    simp only [List.mem_append] at hu ⊢
    rcases hu with hu | hu <;> simp [hu]

theorem keyword_plain {c : Class} {k : Keyword} (h : c.plain = .keyword k) : c = .keyword k := by
  cases c <;> simp_all [Class.plain]

theorem follows_plain (c : Class) : c.plain.follows = c.follows := by
  cases c <;> first | rfl | simp [Class.plain]

/-- The error of a declaration that leaves a bracket open is at the first two tokens of the next
one, or before. -/
theorem error_by_next {u v : List Seen} {w x : Seen} (ho : ∀ t ∈ u ++ w :: x :: v, Own t)
    (hu : LeavesOpen (kinds u)) (hw : w.class_ ∈ declaring) (hx : x.class_.follows = false) :
    ∃ e r, parseTokens .file (u ++ w :: x :: v) = .error (e :: r) ∧ e ∈ u ++ [w, x] := by
  -- No program has these tokens, whatever the ways to read them.
  have none_ : ∀ {xs ys ws : List Seen} {f}, xs = u ++ w :: x :: ws → kinds ys = kinds xs →
      ∀ zs, ¬ grammar.Program Seen.index .file (ys ++ zs) f := by
    rintro xs ys ws f rfl hk zs hp
    simp only [kinds, List.map_append, List.map_cons] at hk
    obtain ⟨u', r₁, rfl, h₁, hr₁⟩ := List.map_eq_append_iff.1 hk
    obtain ⟨w', r₂, rfl, h₂, hr₂⟩ := List.map_eq_cons_iff.1 hr₁
    obtain ⟨x', r, rfl, h₃, _⟩ := List.map_eq_cons_iff.1 hr₂
    obtain ⟨k, _, e⟩ := List.mem_map.1 hw
    have hw' : w'.class_ ∈ declaring := by
      rw [keyword_plain (h₂.trans (by rw [← e]; rfl)), e]; exact hw
    have := unclosed_tree (u := u') (v := r ++ zs) (by simpa using hp)
      (by unfold kinds; rw [h₁]; exact hu) hw'
    rw [← follows_plain, h₃, follows_plain, hx] at this
    cases this
  cases h : parseTokens .file (u ++ w :: x :: v) with
  | tree f =>
    exact absurd ((Grammar.parse_eq_tree sound).1 (parseTokens_eq_tree.1 h))
      (by simpa using none_ rfl rfl [])
  | error r =>
    obtain ⟨xs, ys, ws, f, e, hk, hp⟩ := before_error ho h
    rcases List.append_eq_append_iff.1
      (show (u ++ [w, x]) ++ v = xs ++ r by simpa using e) with ⟨z, h₁, _⟩ | ⟨z, h₁, h₂⟩
    · exact absurd hp (none_ (ws := z) (by simpa using h₁) hk ws)
    · cases z with
      | nil => exact absurd hp (none_ (ws := []) (by simpa using h₁.symm) hk ws)
      | cons t z => exact ⟨t, z ++ v, by rw [h₂]; rfl, by rw [h₁]; simp⟩

/-! ## The tokens of a text -/

theorem merge_mem (ts : List Placed) : ∀ fuel rs us, ∀ v ∈ merge ts fuel rs us,
    v ∈ us ∨ ∃ r c, v = docToken ts r c := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ h => .inl h
  | succ fuel ih =>
    intro rs us v h
    cases rs with
    | nil => exact .inl h
    | cons r rs =>
      cases us with
      | nil =>
        rcases List.mem_cons.1 h with h | h
        · exact .inr ⟨_, _, h⟩
        · exact ih _ _ _ h
      | cons u us =>
        simp only [merge] at h
        split at h
        · rcases List.mem_cons.1 h with h | h
          · exact .inr ⟨_, _, h⟩
          · exact ih _ _ _ h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl List.mem_cons_self
          · exact (ih _ _ _ h).imp (List.mem_cons_of_mem _) id

theorem own_of_readFrom {o l : Nat} {w : Text} {v : Seen} (h : v ∈ readFrom o l w) : Own v := by
  unfold readFrom at h
  rcases merge_mem _ _ _ _ _ h with h | ⟨r, c, rfl⟩
  · exact own_of_classify h
  · intro ts
    exact List.mem_singleton_self _

theorem wordsOf_stop (start : Nat → Bool) (stop : Option Seen) (us : List Seen) :
    ∀ t ∈ wordsOf start stop us, t.val.stop = none ∨ t.val.stop = stop := by
  induction us with
  | nil => simp [wordsOf]
  | cons u us ih =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · simp only
      split <;> simp
    · exact ih t ht

theorem lexFrom_own {cs : Text} {n : Nat} {t : Token Word} (h : t ∈ (lexFrom cs n).1) :
    Own t.val.seen ∧ (∀ s ∈ t.val.stop, Own s) ∧ t.line = t.val.seen.line
      ∧ (t.kind = .doc → isDoc t.val.seen) := by
  unfold lexFrom at h
  simp only at h
  have hk := wordsOf_kind _ _ _ t h
  have hs := List.mem_map_of_mem (f := fun t : Token Word => t.val.seen) h
  rw [wordsOf_seen] at hs
  refine ⟨own_of_readFrom (List.dropLast_subset _ hs), fun s hs => ?_, hk.1, hk.2.1⟩
  rcases wordsOf_stop _ _ _ t h with e | e
  · rw [e] at hs; cases hs
  · rw [e] at hs
    split at hs
    · exact own_of_readFrom (List.mem_of_getLast? hs)
    · cases hs

/-- When a `fn`, a `type`, a `const` or a `test` leaves a bracket open, what follows it breaks by the
second token of the next declaration, whose first is `w`, after its doc comments. -/
theorem breaks_at_next {cs : Text} {n m : Nat} {d docs rest : List (Token Word)}
    {w x : Token Word}
    (ht : ∀ t ∈ d ++ docs ++ w :: x :: rest, t ∈ ((textReader cs).lex n).1)
    (hd : LeavesOpen (d.map (·.val.seen.class_.plain))) (hdocs : ∀ t ∈ docs, t.kind = .doc)
    (hw : w.val.seen.class_ ∈ declaring) (hx : x.val.seen.class_.follows = false)
    (hm : ∀ t ∈ d ++ docs ++ [w, x], t.line ≤ m) :
    ∃ l, (textReader cs).parse (d ++ docs ++ w :: x :: rest) = some l ∧ l ≤ m := by
  have own := fun t h => lexFrom_own (ht t h)
  have hu : LeavesOpen (kinds ((d ++ docs).map (·.val.seen))) := by
    have := hd.docs (ds := docs.map (·.val.seen.class_.plain)) fun c hc => by
      obtain ⟨t, h, rfl⟩ := List.mem_map.1 hc
      have := (own t (by simp [h])).2.2.2 (hdocs t h)
      simp only [isDoc, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | h <;> rw [h] <;> simp [Class.plain]
    simpa [kinds, Function.comp_def] using this
  obtain ⟨e, r, he, hmem⟩ := error_by_next (u := (d ++ docs).map (·.val.seen))
    (w := w.val.seen) (x := x.val.seen)
    (v := rest.map (·.val.seen)
      ++ ((d ++ docs ++ w :: x :: rest).getLast?.bind (·.val.stop)).toList) (fun t h => by
      rw [← List.cons_append, ← List.cons_append, ← List.append_assoc] at h
      rcases List.mem_append.1 h with h | h
      · have h : t ∈ (d ++ docs ++ w :: x :: rest).map (·.val.seen) := by simpa using h
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
        exact (own s hs).1
      · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 h)
        exact (own s (List.mem_of_getLast? hs)).2.1 t h) hu hw hx
  have hp : partError (d ++ docs ++ w :: x :: rest) = some e := by
    unfold partError
    rw [show (d ++ docs ++ w :: x :: rest).map (·.val.seen) = (d ++ docs).map (·.val.seen)
      ++ w.val.seen :: x.val.seen :: rest.map (·.val.seen) by simp]
    simp only [List.append_assoc, List.cons_append] at he ⊢
    rw [he]
  refine ⟨e.line, by simp only [textReader, hp]; rfl, ?_⟩
  have : e ∈ (d ++ docs ++ [w, x]).map (·.val.seen) := by simpa using hmem
  obtain ⟨t, h, rfl⟩ := List.mem_map.1 this
  rw [← (own t (by simp only [List.mem_append, List.mem_cons] at h ⊢; grind)).2.2.1]
  exact hm t h

/-- A function whose body is left open, and one whose parameters are. A block of an `impl` holds
functions, and a macro's tokens can be anything. -/
example :
    let open_ (cs : Text) : Prop :=
      LeavesOpen ((lexFrom cs 1).1.map (·.val.seen.class_.plain))
    open_ (text% "fn f() {\n  let x = 1\n") ∧ open_ (text% "/// f\npub fn f(a: Int,\n")
      ∧ open_ (text% "test \"t\" {\n  if !(a) {\n")
      ∧ ¬ open_ (text% "fn f() {}\n") ∧ ¬ open_ (text% "impl A {\n")
      ∧ ¬ open_ (text% "fn f() { m!(\n") := by
  decide +kernel

end Stilt.Grammar
