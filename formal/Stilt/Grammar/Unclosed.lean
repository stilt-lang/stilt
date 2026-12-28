import Stilt.Grammar.Inside

/-!
# No declaration begins inside another's bracket

In the productions, the words that begin a declaration can't stand between the brackets of
a `fn`, a `type`, a `const` or a `test`. `fn` and `type` do, but only before a bracket or a `<`: in
the type of a function and in a quote. So no program goes on with a declaration while a
bracket is open, whatever the tokens before (`unclosed_tree`).
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-! ## No declaration begins there -/

theorem beginWith_spec {p : Point Term Name} {f : Class → Bool} (h : beginWith p (setWhere f))
    {s : Sym Term Name} (hs : s ∈ p.heads) {a : Seen} (ha : (grammar.begins s).testBit a.index) :
    f a.class_ :=
  mem_setWhere.1 (Grammar.subset_iff.1 h _ (Grammar.testBit_union.2 ⟨s, hs, ha⟩))

theorem bang_term {t : Term} (h : .punct .bang ∈ t.classes) : t = .punct .bang ∨ t = .token := by
  revert h
  cases t with
  | punct p => cases p <;> decide +kernel
  | keyword k => cases k <;> decide +kernel
  | word w => cases w <;> decide +kernel
  | _ => decide +kernel

/-- What the parser is reading at a point: the inside of a declaration, or what comes before its
word, when a bracket opens in the tokens `u` that follow. -/
def Reads (n : Name) (p : Point Term Name) (u : List Seen) : Prop :=
  (n ∈ declared ∨ n ∈ inside)
    ∧ (Inner n p ∨ n ∈ declared ∧ Outer n p ∧ ∃ a ∈ u, a.class_.opens)

theorem Reads.macroAt {n : Name} {p : Point Term Name} {u : List Seen} (h : Reads n p u)
    {s : Sym Term Name} (hs : s ∈ p.heads) : macroAt p s ∧ s ≠ .term .token := by
  rcases h with ⟨hn, hi | ⟨hd, ho, _⟩⟩
  · have := List.all_eq_true.1 (inner_at hn hi) s hs
    simp only [Bool.and_eq_true] at this
    refine ⟨this.1, fun e => ?_⟩
    subst e
    simp at this
  · have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (outer_at hd ho)).2 s hs
    simp only [Bool.and_eq_true] at this
    refine ⟨this.1, fun e => ?_⟩
    subst e
    simp at this

/-- The step over a token that isn't the last before the declaration. -/
theorem Reads.leaf {n : Name} {p : Point Term Name} {a : Seen} {u : List Seen}
    (h : Reads n p (a :: u)) {t : Term} (ht : .term t ∈ p.heads) (ha : a.class_ ∈ t.classes)
    (hal : allowed p (.term t)) : Reads n (p.next (.term t)) u := by
  rcases h with ⟨hn, hi | ⟨hd, ho, b, hb, hop⟩⟩
  · exact ⟨hn, .inl (hi.step ht hal)⟩
  · cases hx : isPrefix (.term t) with
    | false => exact ⟨hn, .inl (.enter hd ho ht hx hal)⟩
    | true =>
      have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (outer_at hd ho)).2 _ ht
      simp only [hx, Bool.and_eq_true, Bool.not_true, Bool.false_or, sets_eq.1] at this
      refine ⟨hn, .inr ⟨hd, ho.step ht hx, b, ?_, hop⟩⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [avoids_spec this.2.2 ha] at hop; cases hop
      · exact hb

/-- The step into a name. -/
theorem Reads.enter {n : Name} {p : Point Term Name} {a : Seen} {u : List Seen}
    (h : Reads n p u) {m : Name} (hm : .node m ∈ p.heads)
    (ha : (grammar.first m).testBit a.index) (hu : ∀ b ∈ u.head?, b = a)
    (hh : ∀ k ∈ holders, .keyword k ∉ kinds u) :
    Reads m [production m] u ∧ usesMacro [production m] = false := by
  have start (hi : m ∈ inside) : Reads m [production m] u :=
    ⟨.inr hi, .inl (.start fun hd => by simp [inside, hd] at hi)⟩
  rcases h with ⟨hn, hi | ⟨hd, ho, b, hb, hop⟩⟩
  · have := List.all_eq_true.1 (inner_at hn hi) _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact ⟨start this.2.1, this.2.2⟩
  · have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (outer_at hd ho)).2 _ hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rcases this.2 with (h | h) | h
    · exact ⟨⟨.inl h.1, .inr ⟨h.1, .start, b, hb, hop⟩⟩, h.2⟩
    · exact ⟨start h.1, h.2⟩
    · cases u with
      | nil => cases hb
      | cons c u =>
        obtain rfl := hu c rfl
        obtain ⟨k, hk, e⟩ := List.mem_map.1 (mem_setOf.1 (Grammar.subset_iff.1 h _ ha))
        exact absurd (List.mem_map.2 ⟨c, List.mem_cons_self, by rw [← e]; rfl⟩) (hh k hk)

/-- The step over a name. -/
theorem Reads.node {n : Name} {p : Point Term Name} {u v : List Seen} (h : Reads n p u) {m : Name}
    (hm : .node m ∈ p.heads) : Reads n (p.next (.node m)) v := by
  rcases h with ⟨hn, hi | ⟨hd, ho, _⟩⟩
  · exact ⟨hn, .inl (hi.step hm rfl)⟩
  · exact ⟨hn, .inl (.enter hd ho hm rfl rfl)⟩

/-- Inside a declaration, a word that begins one is before a bracket or a `<`. `pre` are the tokens
already read, and `u` those that come before the word. -/
theorem word_before_bracket {p : Point Term Name} {f : Forest Term Name Seen} {rest : List Seen}
    (h : grammar.Canon Seen.index p f rest) : ∀ {n : Name} {pre u v : List Seen} {w : Seen},
    f.yield = u ++ w :: v → w.class_ ∈ declaring → (∀ k ∈ holders, .keyword k ∉ kinds u) →
    (∀ a b e, kinds (pre ++ u) = a ++ .lower :: .punct .bang :: e :: b → e.opens = false) →
    (usesMacro p → ∃ a l, pre = a ++ [l] ∧ l.class_.plain = .lower) → Reads n p u →
    ∃ x v', v = x :: v' ∧ x.class_.follows := by
  induction h with
  | nil _ _ => intro n pre u v w hy; cases u <;> cases hy
  | @leaf p t a f rest ht hf ih =>
    intro n pre u v w hy hw hh hu hp hr
    have hc := mem_classes.1 ht.2.1
    obtain ⟨hat, hno⟩ := hr.macroAt ht.1
    cases u with
    | nil =>
      simp only [Forest.yield, List.nil_append, List.cons.injEq] at hy
      obtain ⟨rfl, hy⟩ := hy
      rcases hr with ⟨hn, hi | ⟨_, _, b, hb, _⟩⟩
      · have := List.all_eq_true.1 (inner_at hn hi) _ ht.1
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', sets_eq.2.1,
          sets_eq.2.2.1] at this
        rcases this.2.2 with h | ⟨h₁, h₂⟩
        · exact absurd hw (by simpa using avoids_spec h hc)
        · cases v with
          | nil => rw [hf.nullable_of_yield sound.nonempty hy] at h₁; cases h₁
          | cons x v =>
            obtain ⟨s, hs, hb⟩ := hf.first_token sound.nonempty hy
            exact ⟨x, v, rfl, beginWith_spec h₂ hs hb⟩
      · cases hb
    | cons b u =>
      simp only [Forest.yield, List.cons_append, List.cons.injEq] at hy
      obtain ⟨rfl, hy⟩ := hy
      have hal : allowed p (.term t) := by
        unfold allowed
        split
        · rename_i k he
          cases he
          simp only [decide_eq_true_eq]
          intro hk
          refine hh k hk (List.mem_map.2 ⟨a, List.mem_cons_self, ?_⟩)
          rw [List.mem_singleton.1 hc]
          rfl
        · rename_i he
          cases he
          rw [Bool.not_eq_true']
          refine Bool.eq_false_iff.2 fun hm => ?_
          obtain ⟨q, l, rfl, hl⟩ := hp hm
          have hopen := (Bool.and_eq_true_iff.1 hat).2
          simp only [hm, Bool.not_true, Bool.false_or, sets_eq.1] at hopen
          have hb : a.class_.plain = .punct .bang := by rw [List.mem_singleton.1 hc]; rfl
          cases u with
          | nil =>
            obtain ⟨s, hs, hb⟩ := hf.first_token sound.nonempty hy
            have h₁ := beginWith_spec hopen hs hb
            have : declaring.all fun c => !c.opens := by decide +kernel
            have := List.all_eq_true.1 this _ hw
            rw [h₁] at this
            cases this
          | cons e u =>
            obtain ⟨s, hs, hb'⟩ := hf.first_token sound.nonempty hy
            have h₁ := beginWith_spec hopen hs hb'
            have h₂ := hu (kinds q) (kinds u) e.class_.plain (by simp [kinds, hl, hb])
            rw [opens_plain, h₁] at h₂
            cases h₂
        · rfl
      refine ih (pre := pre ++ [a]) hy hw (fun k hk hm => hh k hk (List.mem_cons_of_mem _ hm))
        (by simpa using hu) (fun hm => ⟨pre, a, rfl, ?_⟩) (hr.leaf ht.1 hc hal)
      have := (Bool.and_eq_true_iff.1 hat).1
      simp only [hm, Bool.not_true, Bool.false_or, sets_eq.2.2.2] at this
      simpa using mem_setWhere.1 (Grammar.subset_iff.1 this _ ht.2.1)
  | @node p m kids f rest ht hk hf ihk ihf =>
    intro n pre u v w hy hw hh hu hp hr
    change grammar.Canon Seen.index [production m] kids _ at hk
    obtain ⟨b, ks, hb⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil sound.nonempty)
    obtain ⟨hm, hfirst, _⟩ := ht b (by rw [hb]; rfl)
    have hmac : usesMacro (p.next (.node m)) → False := fun h => by
      have := (Bool.and_eq_true_iff.1 (hr.macroAt hm).1).1
      simp [h] at this
    -- The word is after the name, or in it.
    have after : ∀ z, u = kids.yield ++ z → f.yield = z ++ w :: v →
        ∃ x v', v = x :: v' ∧ x.class_.follows := by
      rintro z rfl hz
      exact ihf (pre := pre ++ kids.yield) hz hw
        (fun k hk hm => hh k hk (by simp only [kinds, List.map_append]; exact List.mem_append_right _ hm))
        (by simpa using hu) (fun h => (hmac h).elim) (hr.node hm)
    rcases List.append_eq_append_iff.1 (show kids.yield ++ f.yield = u ++ w :: v from hy) with
      ⟨z, h₁, h₂⟩ | ⟨z, h₁, h₂⟩
    · exact after z h₁ h₂
    · cases z with
      | nil => exact after [] (by simpa using h₁.symm) h₂.symm
      | cons c z =>
        simp only [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, rfl⟩ := h₂
        have hin := hr.enter hm hfirst (fun c hc => by
          rw [hb] at h₁
          cases u with
          | nil => cases hc
          | cons d u => cases hc; exact (List.cons.inj h₁).1.symm) hh
        obtain ⟨x, v', rfl, hx⟩ := ihk (pre := pre) h₁ hw hh hu
          (fun h => by
            change usesMacro [production m] = true at h
            rw [hin.2] at h
            cases h) hin.1
        exact ⟨x, v' ++ f.yield, rfl, hx⟩

theorem file_heads : (Point.heads [production .file]).all (fun s =>
    s = .term (.keyword .module) ∨ s = .term .endOfFile ∨ s = .node .item) := by decide +kernel

theorem item_heads : (Point.next [production .file] (.node .item)).heads.all (fun s =>
    s = .term .sep ∨ s = .term .endOfFile) := by decide +kernel

/-- Nothing follows the end of a file. -/
theorem after_end : (Point.next [production .file] (.term .endOfFile)).heads = []
    ∧ (Point.next (Point.next [production .file] (.node .item)) (.term .endOfFile)).heads = [] := by
  decide +kernel

theorem opens_of_depth : ∀ {us : List Seen}, 0 < depth (kinds us) → ∃ a ∈ us, a.class_.opens := by
  intro us
  induction us with
  | nil => intro h; simp [kinds, depth] at h
  | cons u us ih =>
    intro h
    cases hu : u.class_.opens with
    | true => exact ⟨u, List.mem_cons_self, hu⟩
    | false =>
      have hw : u.class_.weight ≤ 0 := by
        unfold Class.weight; rw [hu]; simp only [Bool.false_eq_true, ite_false]; split <;> decide
      simp only [kinds, List.map_cons, depth, weight_plain] at h
      obtain ⟨a, ha, h⟩ := ih (by simp only [kinds]; omega)
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- While a bracket of a declaration is open, no program goes on with a word that begins one, unless
the token after it is a bracket or a `<`. -/
theorem unclosed_tree {u v : List Seen} {w x : Seen} {f : Forest Term Name Seen}
    (h : grammar.Program Seen.index .file (u ++ w :: x :: v) f) (hu : LeavesOpen (kinds u))
    (hw : w.class_ ∈ declaring) : x.class_.follows := by
  obtain ⟨hc, hy⟩ := h
  have hne : u ≠ [] := by rintro rfl; have := hu.opened; simp [kinds, depth] at this
  cases hc with
  | nil _ _ => cases u <;> cases hy
  | @leaf _ t a f _ ht hf =>
    cases u with
    | nil => exact absurd rfl hne
    | cons b u =>
      simp only [Forest.yield, List.cons_append, List.cons.injEq] at hy
      obtain ⟨rfl, hy⟩ := hy
      have := List.all_eq_true.1 file_heads _ ht.1
      simp only [Sym.term.injEq, reduceCtorEq, or_false, decide_eq_true_eq] at this
      rcases this with rfl | rfl
      · have hc := List.mem_singleton.1 (mem_classes.1 ht.2.1)
        exact absurd (List.mem_map.2 ⟨a, List.mem_cons_self, by rw [hc]; rfl⟩)
          (hu.held .module (by decide))
      · obtain ⟨c, vs, e⟩ := List.exists_cons_of_ne_nil (l := u ++ w :: x :: v) (by simp)
        obtain ⟨s, hs, _⟩ := hf.first_token sound.nonempty (hy.trans e)
        rw [show grammar.rhs .file = production .file from rfl, after_end.1] at hs
        cases hs
  | @node _ m kids f _ ht hk hf =>
    obtain ⟨b, ks, hb⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil sound.nonempty)
    have hm := List.all_eq_true.1 file_heads _ (ht b (by rw [hb]; rfl)).1
    simp only [Sym.node.injEq, reduceCtorEq, false_or, decide_eq_true_eq] at hm
    subst hm
    change grammar.Canon Seen.index [production .item] kids _ at hk
    -- The declaration doesn't end before the word: a bracket is open there, and no separator ends it.
    have after : ∀ z, u = kids.yield ++ z → f.yield ≠ z ++ w :: x :: v := by
      rintro z rfl hz
      have hd := balanced hk
      cases z with
      | nil => have := hu.opened; simp [hd] at this
      | cons s z =>
        obtain ⟨y, hy, hs⟩ := hf.first_token sound.nonempty hz
        have := List.all_eq_true.1 item_heads y hy
        simp only [decide_eq_true_eq] at this
        rcases this with rfl | rfl
        · have hs := List.mem_singleton.1 (mem_classes.1 hs)
          exact hu.whole kids.yield.length (by simp [kinds])
            (by simp [kinds, hs, Class.plain]) (by simpa [kinds] using hd)
        · have hs := List.mem_singleton.1 (mem_classes.1 hs)
          exact hu.ended (List.mem_map.2 ⟨s, by simp, by rw [hs]; rfl⟩)
    rcases List.append_eq_append_iff.1
      (show kids.yield ++ f.yield = u ++ w :: x :: v from hy) with ⟨z, h₁, h₂⟩ | ⟨z, h₁, h₂⟩
    · exact absurd h₂ (after z h₁)
    · cases z with
      | nil => exact absurd h₂.symm (after [] (by simpa using h₁.symm))
      | cons c z =>
        simp only [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, h₂⟩ := h₂
        obtain ⟨x', v', rfl, hx⟩ := word_before_bracket hk (pre := []) h₁ hw hu.held
          (fun a b e h => by
            have := hu.used a.length (by simp at h; simp [h]) (by simp at h; simp [h])
              (by simp at h; simp [h])
            simp at h
            simpa [h] using this)
          (fun h => absurd h (by decide +kernel))
          (show Reads .item [production .item] u from
            ⟨.inl (by decide), .inr ⟨by decide, .start, opens_of_depth hu.opened⟩⟩)
        cases h₂
        exact hx

end Stilt.Grammar
