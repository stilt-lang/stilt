import Stilt.Library.Json.Parse

/-!
# Where `parse` fails, first half

`parse` raises at the first character that no JSON value can continue with, or at the end of
the text (std.json-parsing). `reads_error` proves that the text before the failure begins some
JSON text. `Stilt.Library.Json.Position` proves that no JSON text goes on with the byte at the
failure, and what its line and column are.
-/

namespace Stilt.Library.Json

theorem prefix_cons {a : Nat} {p q : List Nat} (h : p <+: q) : a :: p <+: a :: q :=
  List.cons_prefix_cons.2 ⟨rfl, h⟩

theorem prefix_append {a p q : List Nat} (h : p <+: q) : a ++ p <+: a ++ q :=
  (List.prefix_append_right_inj a).2 h

/-- The shortest member, which any `{` or `,` can go on with after whitespace. -/
theorem null_member {d : Nat} {a k t b : List Nat} (ha : Ws a) (hk : Chars k t) (hb : Ws b) :
    Reads d (.members [(t, .null)]) (a ++ 34 :: (k ++ 34 :: (b ++ 58 :: ([] ++ (nullText ++ []))))) :=
  .member ha hk hb ws_nil .null ws_nil

theorem reads_error (turns : Nat) :
    (∀ d r e, d ≤ 512 → 2 * r.length + 2 ≤ turns → value turns d r = .error e →
      ∃ p a v w, r = p ++ e ∧ p <+: a ++ w ∧ Ws a ∧ Reads d (.value v) w) ∧
    (∀ d items r e, d ≤ 512 → 2 * r.length + 3 ≤ turns → array turns d items r = .error e →
      ∃ p vs w, r = p ++ e ∧ p <+: w ∧ Reads d (.elements vs) w) ∧
    ∀ d members r e, d ≤ 512 → 2 * r.length + 3 ≤ turns → object turns d members r = .error e →
      ∃ p ms w, r = p ++ e ∧ p <+: w ∧ Reads d (.members ms) w := by
  induction turns with
  | zero => exact ⟨fun _ _ _ _ h => (by omega), fun _ _ _ _ _ h => (by omega),
      fun _ _ _ _ _ h => by omega⟩
  | succ turns ih =>
    obtain ⟨ihv, iha, iho⟩ := ih
    refine ⟨fun d r e hd ht h => ?_, fun d items r e hd ht h => ?_,
      fun d members r e hd ht h => ?_⟩
    · unfold value at h
      dsimp only at h
      obtain ⟨a, ha, hr, -⟩ := space_spec r
      generalize space r = q at *
      have hlen : a.length + q.length = r.length := by rw [hr, List.length_append]
      subst hr
      split at h
      · cases h
        exact ⟨a, a, .null, nullText, rfl, List.prefix_append _ _, ha, .null⟩
      rename_i h512
      split at h
      · obtain ⟨p, h1, h2⟩ := word_error word_null (map_error.1 h)
        exact ⟨a ++ p, a, _, _, by rw [h1, List.append_assoc], prefix_append h2, ha, .null⟩
      split at h
      · obtain ⟨p, h1, h2⟩ := word_error word_true (map_error.1 h)
        exact ⟨a ++ p, a, _, _, by rw [h1, List.append_assoc], prefix_append h2, ha, .true⟩
      split at h
      · obtain ⟨p, h1, h2⟩ := word_error word_false (map_error.1 h)
        exact ⟨a ++ p, a, _, _, by rw [h1, List.append_assoc], prefix_append h2, ha, .false⟩
      split at h
      · rename_i h34
        obtain ⟨p, w, t, h1, h2, hw⟩ := string_error h34 (map_error.1 h)
        exact ⟨a ++ p, a, _, _, by rw [h1, List.append_assoc], prefix_append h2, ha, .text hw⟩
      split at h
      · rename_i h91
        have hq := of_peek h91 (by decide)
        have hd' : d < 512 := by
          have : ¬ d = 512 := fun h => h512 ⟨.inl h91, h⟩
          omega
        obtain ⟨b, hb, hs, -⟩ := space_spec q.tail
        have hl := congrArg List.length hq
        have hl' := congrArg List.length hs
        rw [List.length_cons] at hl
        rw [List.length_append] at hl'
        generalize space q.tail = q' at *
        split at h
        · cases h
        · obtain ⟨p, vs, w, h1, h2, hw⟩ := iha _ _ _ _ (by omega) (by omega) (map_error.1 h)
          refine ⟨a ++ 91 :: (b ++ p), a, _, _, ?_, ?_, ha, .array hd' (hw.space_elements hb)⟩
          · rw [hq, hs, h1]; simp
          · rw [List.append_assoc]
            exact prefix_append (prefix_cons (prefix_append (h2.trans (List.prefix_append _ _))))
      split at h
      · rename_i h123
        have hq := of_peek h123 (by decide)
        have hd' : d < 512 := by
          have : ¬ d = 512 := fun h => h512 ⟨.inr h123, h⟩
          omega
        obtain ⟨b, hb, hs, -⟩ := space_spec q.tail
        have hl := congrArg List.length hq
        have hl' := congrArg List.length hs
        rw [List.length_cons] at hl
        rw [List.length_append] at hl'
        generalize space q.tail = q' at *
        split at h
        · cases h
        · obtain ⟨p, vs, w, h1, h2, hw⟩ := iho _ _ _ _ (by omega) (by omega) (map_error.1 h)
          refine ⟨a ++ 123 :: (b ++ p), a, _, _, ?_, ?_, ha, .object hd' (hw.space_members hb)⟩
          · rw [hq, hs, h1]; simp
          · rw [List.append_assoc]
            exact prefix_append (prefix_cons (prefix_append (h2.trans (List.prefix_append _ _))))
      split at h
      · obtain ⟨p, h1, h2⟩ := number_error h
        exact ⟨a ++ p, a, _, _, by rw [h1, List.append_assoc],
          prefix_append (List.prefix_append _ _), ha, .number h2⟩
      · cases h
        exact ⟨a, a, .null, nullText, rfl, List.prefix_append _ _, ha, .null⟩
    · unfold array at h
      replace h := bind_error.1 h
      rcases h with h | ⟨⟨v, r1⟩, h1, h⟩
      · obtain ⟨p, a, v, w, hr, hp, ha, hw⟩ := ihv _ _ _ hd (by omega) h
        exact ⟨p, [v], _, hr, by rw [List.append_nil]; exact hp, .element ha hw ws_nil⟩
      obtain ⟨a, w, ha, hv, rfl⟩ := (reads_ok _).1 _ _ _ _ hd h1
      obtain ⟨b, hb, hs, -⟩ := space_spec r1
      dsimp only at h
      generalize space r1 = q at *
      subst hs
      split at h
      · cases h
      split at h
      · cases h
        exact ⟨a ++ (w ++ b), [v], _, by simp, List.prefix_refl _, .element ha hv hb⟩
      · rename_i h44
        have hq := of_peek (Decidable.not_not.1 h44) (by decide)
        have hl := congrArg List.length hq
        simp only [List.length_append, List.length_cons] at hl ht
        obtain ⟨p, vs, w', h1, h2, hw⟩ := iha _ _ _ _ hd (by omega) h
        refine ⟨a ++ (w ++ (b ++ 44 :: p)), _, _, by rw [hq, h1]; simp, ?_, .elements ha hv hb hw⟩
        exact prefix_append (prefix_append (prefix_append (prefix_cons h2)))
    · unfold object at h
      obtain ⟨a, ha, hr, -⟩ := space_spec r
      dsimp only at h
      generalize space r = q at *
      subst hr
      split at h
      · cases h
        exact ⟨a, _, _, rfl, List.prefix_append _ _, null_member ha .nil ws_nil⟩
      rename_i h34
      have h34 := Decidable.not_not.1 h34
      replace h := bind_error.1 h
      rcases h with h | ⟨⟨t, r1⟩, h1, h⟩
      · obtain ⟨p, k, t, h1, h2, hk⟩ := string_error h34 h
        refine ⟨a ++ p, _, _, by rw [h1, List.append_assoc], ?_, null_member ha hk ws_nil⟩
        refine prefix_append (h2.trans (prefix_cons (prefix_append ?_)))
        exact prefix_cons List.nil_prefix
      obtain ⟨k, hk, rfl⟩ := string_ok h34 h1
      obtain ⟨b, hb, hs, -⟩ := space_spec r1
      dsimp only at h
      generalize space r1 = q at *
      subst hs
      split at h
      · cases h
        refine ⟨a ++ 34 :: (k ++ 34 :: b), _, _, by simp, ?_, null_member ha hk hb⟩
        exact prefix_append (prefix_cons (prefix_append (prefix_cons (List.prefix_append _ _))))
      rename_i h58
      have hq := of_peek (Decidable.not_not.1 h58) (by decide)
      have hl := congrArg List.length hq
      simp only [List.length_append, List.length_cons] at hl ht
      replace h := bind_error.1 h
      rcases h with h | ⟨⟨v, r2⟩, h2, h⟩
      · obtain ⟨p, c, v, w, h1, h2, hc, hw⟩ := ihv _ _ _ hd (by omega) h
        refine ⟨a ++ 34 :: (k ++ 34 :: (b ++ 58 :: p)), _, _, by rw [hq, h1]; simp, ?_,
          .member ha hk hb hc hw ws_nil⟩
        refine prefix_append (prefix_cons (prefix_append (prefix_cons (prefix_append
          (prefix_cons ?_)))))
        rw [List.append_nil]; exact h2
      obtain ⟨c, w, hc, hv, h3⟩ := (reads_ok _).1 _ _ _ _ hd h2
      obtain ⟨e', he, hs, -⟩ := space_spec r2
      rw [h3] at hq
      have hl' := congrArg List.length h3
      dsimp only at h
      generalize space r2 = q' at *
      subst hs
      split at h
      · cases h
      split at h
      · cases h
        exact ⟨a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ e')))), _, _, by rw [hq]; simp,
          List.prefix_refl _, .member ha hk hb hc hv he⟩
      · rename_i h44
        have hq' := of_peek (Decidable.not_not.1 h44) (by decide)
        have hl'' := congrArg List.length hq'
        simp only [List.length_append, List.length_cons] at hl' hl''
        obtain ⟨p, ms, w', h1, h2, hw⟩ := iho _ _ _ _ hd (by omega) h
        refine ⟨a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ (e' ++ 44 :: p))))), _, _,
          by rw [hq, hq', h1]; simp, ?_, .members ha hk hb hc hv he hw⟩
        exact prefix_append (prefix_cons (prefix_append (prefix_cons (prefix_append (prefix_cons
          (prefix_append (prefix_append (prefix_append (prefix_cons h2)))))))))

/-- What stands before the position where `parse` fails begins some JSON text. -/
theorem parse_viable {text e : List Nat} (h : parseBytes text = .error e) :
    ∃ p x v, text = p ++ e ∧ Text (p ++ x) v := by
  unfold parseBytes at h
  replace h := bind_error.1 h
  rcases h with h | ⟨⟨v, r⟩, h1, h⟩
  · obtain ⟨p, a, v, w, ht, ⟨x, hx⟩, ha, hw⟩ := (reads_error _).1 _ _ _ (by omega) (by simp [enough]) h
    exact ⟨p, x, v, ht, a, w, [], ha, hw, ws_nil, by rw [hx, List.append_nil]⟩
  · obtain ⟨a, w, ha, hw, rfl⟩ := (reads_ok _).1 _ _ _ _ (by omega) h1
    obtain ⟨c, hc, hr, -⟩ := space_spec r
    dsimp only at h
    split at h
    · cases h
      refine ⟨a ++ (w ++ c), [], v, ?_, a, w, c, ha, hw, hc, by simp⟩
      conv => lhs; rw [hr]
      simp
    · cases h

end Stilt.Library.Json
