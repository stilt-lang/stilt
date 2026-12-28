import Stilt.Tasks.Order.Names

/-!
# A later thread's step commutes with the first's

When both the first thread that hasn't ended and a later one can take a step, taking one doesn't
stop the other, and both orders lead to one run (`commute`). The waits of `Lang.step` are what
makes it so: a later thread that reaches a shared value knows that no thread before it does, and
one that waits for a task finds its value where it was.
-/

namespace Stilt

namespace Order

variable {S C V : Type} {L : Lang S C V} {b m a new new' : List (Thread S V)} {t f : Thread S V}
  {w w₁ w₂ : World C} {st st' : Option Nat}

theorem over_going {s : S} (h : t.code = .going s) : t.over = false := by simp [Thread.over, h]

/-- A thread that takes a step hasn't ended. -/
theorem step_going (h : L.step b t w = some (new, w₁, st)) : ∃ s, t.code = .going s := by
  unfold Lang.step at h
  split at h
  · cases h
  · rename_i s hs; exact ⟨s, hs⟩

/-- A thread that reaches no shared value leaves them as they were, does the same whatever they
hold, and leads to threads that reach none. -/
theorem step_quiet (hq : L.reaches t = false) (h : L.step b t w = some (new, w₁, st)) :
    w₁.cells = w.cells ∧ (∀ t' ∈ new, L.reaches t' = false) ∧
      ∀ c, L.step b t { w with cells := c } = some (new, { w₁ with cells := c }, st) := by
  obtain ⟨s, hs⟩ := step_going h
  have hs' := L.quiet s (by simpa [Lang.reaches, hs] using hq)
  have one : ∀ {t' : Thread S V} {s' : S}, t'.code = .going s' → L.holds s' = false →
      ∀ u ∈ [t'], L.reaches u = false := fun ht hs u hu => by
    cases List.mem_singleton.1 hu; simpa [Lang.reaches, ht] using hs
  simp only [Lang.step, hs] at h ⊢
  split at h <;> rename_i ha <;> simp only [ha, Act.Quiet] at hs' ⊢
  · cases h; exact ⟨rfl, one rfl hs', fun _ => rfl⟩
  · split at h <;> cases h
    rename_i hb
    exact ⟨rfl, one rfl (hs' _), fun _ => by simp only [hb, ↓reduceIte]⟩
  · cases h
    refine ⟨rfl, fun u hu => ?_, fun _ => rfl⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hs'.1
    · exact one rfl (hs'.2 _) u hu
  · obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact ⟨rfl, one rfl (hs' _), fun _ => by simp only [hv, Option.map_some]⟩
  · cases h
    exact ⟨rfl, fun u hu => by cases List.mem_singleton.1 hu; rfl, fun _ => rfl⟩
  · split at h <;> cases h
    rename_i hb
    exact ⟨rfl, fun u hu => by cases List.mem_singleton.1 hu; exact hq,
      fun _ => by simp only [hb, ↓reduceIte]⟩

/-- What a thread that isn't the first does. It neither reads nor ends the run. Either it leaves
the world alone, and does the same after any threads among which the tasks it may wait for have
their values, or it reaches the shared values, which no thread before it does. -/
theorem step_later (hb : b.all (·.over) = false) (h : L.step b t w = some (new, w₁, st)) :
    st = none ∧
      ((w₁ = w ∧ ∀ (b' : List (Thread S V)) (w' : World C),
          (∀ i v, value? b i = some v → value? b' i = some v) →
            L.step b' t w' = some (new, w', none)) ∨
        (b.all (!L.reaches ·) = true ∧ w₁ = { w with cells := w₁.cells } ∧
          ∀ (b' : List (Thread S V)) (w' : World C), b'.all (!L.reaches ·) = true →
            w'.cells = w.cells → L.step b' t w' = some (new, { w' with cells := w₁.cells }, none)))
    := by
  obtain ⟨s, hs⟩ := step_going h
  simp only [Lang.step, hs] at h ⊢
  split at h
  · cases h; exact ⟨rfl, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩
  · rw [hb] at h; cases h
  · split at h <;> cases h
    rename_i hr
    exact ⟨rfl, .inr ⟨hr, rfl, fun b' w' hb' hc => by simp only [hb', hc, ↓reduceIte]⟩⟩
  · cases h; exact ⟨rfl, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩
  · obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact ⟨rfl, .inl ⟨rfl, fun b' _ hb' => by simp only [hb' _ _ hv, Option.map_some]⟩⟩
  · cases h; exact ⟨rfl, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩
  · rw [hb] at h; cases h

/-- **The steps of the first thread that hasn't ended, `f`, and of a later one, `t`, commute.** -/
theorem step_commute (hf : f.over = false) (hn : Named (b ++ f :: m))
    (h₁ : L.step b f w = some (new, w₁, st))
    (h₂ : L.step (b ++ f :: m) t w = some (new', w₂, st')) :
    st' = none ∧ ∃ w₃, L.step b f w₂ = some (new, w₃, st) ∧
      L.step (b ++ new ++ m) t w₁ = some (new', w₃, none) := by
  have hall : (b ++ f :: m).all (·.over) = false := by simp [hf]
  obtain ⟨hst, h | h⟩ := step_later hall h₂
  · obtain ⟨rfl, h⟩ := h
    have ha := Lang.step_apart h₁
    exact ⟨hst, w₁, h₁, h _ _ fun i v hv => value?_replace hv hf (named_replace hn ha.1 ha.2)⟩
  · obtain ⟨hr, hw, h⟩ := h
    have hr' : (∀ u ∈ b, L.reaches u = false) ∧ L.reaches f = false ∧
        ∀ u ∈ m, L.reaches u = false := by simpa using hr
    obtain ⟨hc, hnew, hstep⟩ := step_quiet hr'.2.1 h₁
    refine ⟨hst, { w₁ with cells := w₂.cells }, by rw [hw]; exact hstep _, h _ _ ?_ hc⟩
    simpa [or_imp, forall_and] using ⟨hr'.1, hnew, hr'.2.2⟩

/-! ## The same, of runs -/

theorem stepAt_iff {i : Nat} {r r' : Run S C V} : L.stepAt i r = some r' ↔
    ∃ b t a new w st, r.over = none ∧ r.threads = b ++ t :: a ∧ b.length = i ∧
      L.step b t r.world = some (new, w, st) ∧
        r' = ⟨b ++ new ++ (if st.isSome then [] else a), w, st⟩ := by
  constructor
  · intro h
    unfold Lang.stepAt at h
    split at h
    · rename_i t ho ht
      obtain ⟨⟨new, w, st⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hi, hg⟩ := List.getElem?_eq_some_iff.1 ht
      refine ⟨_, t, _, new, w, st, ho, ?_, List.length_take_of_le (Nat.le_of_lt hi), hs, he.symm⟩
      rw [← hg, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    · cases h
  · rintro ⟨b, t, a, new, w, st, ho, ht, rfl, hs, rfl⟩
    obtain ⟨ts, wo, o⟩ := r
    simp only at ho ht hs
    subst ho ht
    simp [Lang.stepAt, hs]

/-- The first thread that hasn't ended, and those before it. -/
theorem front_split {r : Run S C V} (h : r.threads.all (·.over) = false) :
    ∃ b f a, r.threads = b ++ f :: a ∧ b.length = front r ∧ b.all (·.over) = true ∧
      f.over = false := by
  have key : ∀ ts : List (Thread S V), ts.all (·.over) = false →
      ∃ b f a, ts = b ++ f :: a ∧ b.length = ts.findIdx (!·.over) ∧ b.all (·.over) = true ∧
        f.over = false := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro h
      cases ht : t.over with
      | false => exact ⟨[], t, ts, rfl, by simp [List.findIdx_cons, ht], rfl, ht⟩
      | true =>
        obtain ⟨b, f, a, he, hl, hb, hf⟩ := ih (by simpa [ht] using h)
        exact ⟨t :: b, f, a, by rw [he]; rfl, by simp [List.findIdx_cons, ht, hl], by simp [ht, hb],
          hf⟩
  exact key _ h

theorem stepAt_named {i : Nat} {r r' : Run S C V} (hn : Named r.threads)
    (h : L.stepAt i r = some r') : Named r'.threads := by
  obtain ⟨b, t, a, new, w, st, _, ht, _, hs, rfl⟩ := stepAt_iff.1 h
  rw [ht] at hn
  have ha := Lang.step_apart hs
  have := named_replace hn ha.1 ha.2
  cases st with
  | none => exact this
  | some _ =>
    show Named (b ++ new ++ [])
    rw [List.append_nil]; exact (List.pairwise_append.1 this).1

/-- A run that has ended takes no step. -/
theorem stepAt_ended {i : Nat} {r : Run S C V} (h : r.ended = true) : L.stepAt i r = none := by
  cases hs : L.stepAt i r with
  | none => rfl
  | some r' =>
    obtain ⟨b, t, a, new, w, st, ho, ht, _, hs, _⟩ := stepAt_iff.1 hs
    obtain ⟨s, hc⟩ := step_going hs
    simp [Run.ended, ho, ht, over_going hc] at h

/-- Nothing after a thread that hasn't ended shows. -/
theorem shown_upto (hf : f.over = false) (x : List (Thread S V)) :
    shown (b ++ f :: x) = shown (b ++ [f]) := by
  induction b with
  | nil => simp [shown, hf]
  | cons u us ih => simp only [List.cons_append, shown, ih]

/-- **A step of a thread after the first that hasn't ended, and a step of that first one**, taken
in either order, lead to one run, or to two that a panic or an `exit` ended alike. -/
theorem commute {i : Nat} {r r₁ r₂ : Run S C V} (hn : Named r.threads) (hi : i ≠ front r)
    (h₁ : L.stepAt (front r) r = some r₁) (h₂ : L.stepAt i r = some r₂) :
    shown r₂.threads = shown r.threads ∧ ∃ r₃, L.stepAt (front r₂) r₂ = some r₃ ∧
      ((∃ j, L.stepAt j r₁ = some r₃) ∨
        r₁.over.isSome ∧ r₃.over = r₁.over ∧ r₃.threads = r₁.threads) := by
  obtain ⟨b, f, a, new, w₁, st, ho, ht, hl, hs, rfl⟩ := stepAt_iff.1 h₁
  obtain ⟨b', t, a', new', w₂, st', _, ht', hl', hs', rfl⟩ := stepAt_iff.1 h₂
  obtain ⟨sf, hf⟩ := step_going hs
  obtain ⟨s, hc⟩ := step_going hs'
  have hfo := over_going hf
  have hall : r.threads.all (·.over) = false := by simp [ht, hfo]
  -- The threads before the first that hasn't ended have ended, so `t` comes after it.
  obtain ⟨b₀, f₀, a₀, he, hl₀, hb, _⟩ := front_split hall
  obtain ⟨rfl, he⟩ := List.append_inj (he.symm.trans ht) (hl₀.trans hl.symm)
  cases he
  have hlt : b₀.length < b'.length := by
    rcases Nat.lt_or_ge b₀.length b'.length with h | h
    · exact h
    · have h : b'.length < b₀.length := by omega
      have hm : t ∈ b₀ := by
        have := congrArg (·[b'.length]?) (ht.symm.trans ht')
        simp only [List.getElem?_append_left h, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at this
        exact List.mem_of_getElem? this
      have := List.all_eq_true.1 hb t hm
      rw [over_going hc] at this; cases this
  obtain ⟨m, rfl⟩ : ∃ m, b' = b₀ ++ f :: m := by
    have hp : b₀ ++ [f] <+: b' := by
      refine List.prefix_of_prefix_length_le (l₃ := r.threads) ?_ ?_ (by simp; omega)
      · rw [ht]; exact ⟨a, by simp⟩
      · rw [ht']; exact List.prefix_append _ _
    obtain ⟨m, hm⟩ := hp
    exact ⟨m, by rw [← hm]; simp⟩
  have ha : a = m ++ t :: a' := by
    have := ht.symm.trans ht'
    simpa using this
  subst ha
  obtain ⟨rfl, w₃, h₃, h₄⟩ := step_commute hfo
    (hn := by rw [ht'] at hn; exact (List.pairwise_append.1 hn).1) hs hs'
  have front₂ : front (⟨b₀ ++ f :: (m ++ new' ++ a'), w₂, none⟩ : Run S C V) = b₀.length := by
    have : ∀ x ∈ b₀, (!x.over) = false := by simpa using hb
    simp only [front, List.findIdx_append, List.findIdx_eq_length.2 this, List.findIdx_cons, hfo]
    simp
  refine ⟨?_, ⟨b₀ ++ new ++ (if st.isSome then [] else m ++ new' ++ a'), w₃, st⟩, ?_, ?_⟩
  · rw [ht]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.cons_append]
    rw [shown_upto hfo, shown_upto hfo (m ++ t :: a')]
  · refine stepAt_iff.2 ⟨b₀, f, m ++ new' ++ a', new, w₃, st, rfl, ?_, ?_, h₃, rfl⟩
    · simp
    · rw [← front₂]; simp
  · cases st with
    | some n => exact .inr ⟨rfl, rfl, rfl⟩
    | none =>
      refine .inl ⟨_, stepAt_iff.2 ⟨b₀ ++ new ++ m, t, a', new', w₃, none, rfl, ?_, rfl, h₄, ?_⟩⟩
      · simp
      · simp

end Order

end Stilt
