import Stilt.Grammar.Engine

/-!
# Every text of tokens has one answer

`parse` gives the parser enough depth for any tokens, so it always answers: with a
tree, or with the first token that can't go on. `parse_eq_tree` shows that it finds
the one tree that `Canon` describes, if there is one. `parse_eq_error` shows that no
text that shares the tokens up to the error's, that one included, has a tree.
-/

namespace Stilt.Grammar.Grammar

variable {T N A : Type} [DecidableEq T] [DecidableEq N]
variable {g : Grammar T N} {cls : A → Nat} {rank : N → Nat} {bound : Nat}

/-- The names that can come next at a point have ranks below `h`. -/
def Below (rank : N → Nat) (p : Point T N) (h : Nat) : Prop :=
  ∀ m, .node m ∈ p.heads → rank m < h

theorem below_rhs (hg : g.Sound rank bound) (n : N) : Below rank [g.rhs n] (rank n) := by
  intro m hm
  refine hg.lower n m ?_
  simpa [Point.heads, List.mem_eraseDups] using hm

theorem below_bound (hg : g.Sound rank bound) (p : Point T N) : Below rank p bound :=
  fun m _ => hg.bounded m

/-- With enough depth, the parser answers. -/
theorem run_answers (hg : g.Sound rank bound) {fuel : Nat} {p : Point T N} {h : Nat}
    {ts : List A} (hp : Below rank p h) (hh : h ≤ bound)
    (hf : ts.length * (bound + 1) + h < fuel) : g.run cls fuel p ts ≠ .shallow := by
  induction fuel generalizing p h ts with
  | zero => omega
  | succ fuel ih =>
    have stop : ∀ ts : List A,
        (if p.nullable then Result.done (T := T) (N := N) .nil ts else .stuck ts) ≠ .shallow := by
      intro ts
      split <;> simp
    cases ts with
    | nil => exact stop []
    | cons a ts =>
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hf
      have next : ∀ (q : Point T N) (us : List A), us.length ≤ ts.length →
          g.run cls fuel q us ≠ .shallow := by
        intro q us hl
        refine ih (below_bound hg q) (Nat.le_refl _) ?_
        have := Nat.mul_le_mul_right (bound + 1) hl
        omega
      simp only [run]
      split
      · exact stop _
      · split
        · simp
        · exact next _ _ (Nat.le_refl _)
      · rename_i n hc
        have hn : rank n < h := hp n (choose_takes hc).1
        have inner : g.run cls fuel [g.rhs n] (a :: ts) ≠ .shallow := by
          refine ih (below_rhs hg n) (by omega) ?_
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        split
        · rename_i kids us hk
          have hl : us.length ≤ ts.length := by
            obtain ⟨hy, hcanon⟩ := run_sound hg.nonempty hk
            have := List.length_pos_iff.2 (hcanon.yield_ne_nil hg.nonempty)
            have := congrArg List.length hy
            simp only [List.length_cons, List.length_append] at this
            omega
          split
          · simp
          · exact next _ _ hl
        · exact inner

/-- More depth changes no answer. -/
theorem run_mono {fuel : Nat} {p : Point T N} {ts : List A}
    (h : g.run cls fuel p ts ≠ .shallow) (k : Nat) :
    g.run cls (fuel + k) p ts = g.run cls fuel p ts := by
  induction fuel generalizing p ts with
  | zero => exact absurd rfl h
  | succ fuel ih =>
    rw [Nat.add_right_comm]
    cases ts with
    | nil => rfl
    | cons a ts =>
      simp only [run] at h ⊢
      cases hc : g.choose p (cls a) with
      | none => rfl
      | some s =>
        rw [hc] at h
        cases s with
        | term t =>
          simp only at h ⊢
          rw [ih (fun e => by rw [e] at h; exact h rfl)]
        | node n =>
          simp only at h ⊢
          have h₁ : g.run cls fuel [g.rhs n] (a :: ts) ≠ .shallow :=
            fun e => by rw [e] at h; exact h rfl
          rw [ih h₁]
          cases hr : g.run cls fuel [g.rhs n] (a :: ts) with
          | done kids us =>
            rw [hr] at h
            simp only at h ⊢
            rw [ih (fun e => by rw [e] at h; exact h rfl)]
          | stuck us => rfl
          | shallow => exact absurd hr h₁

/-- What a text of tokens is. -/
inductive Answer (T N A : Type) where
  | tree (f : Forest T N A)
  /-- The first token that can't go on, with those after it. It is the end of the text if there is
  none. -/
  | error (rest : List A)

/-- Parses a whole text as the production `n`. -/
def parse (g : Grammar T N) (cls : A → Nat) (bound : Nat) (n : N) (ts : List A) :
    Answer T N A :=
  match g.run cls (ts.length * (bound + 1) + bound + 1) [g.rhs n] ts with
  | .done f [] => .tree f
  | .done _ rest | .stuck rest => .error rest
  | .shallow => .error ts

/-- `Program g cls n ts f`: `f` is the tree of the whole text `ts`, read as the production `n`. -/
def Program (g : Grammar T N) (cls : A → Nat) (n : N) (ts : List A) (f : Forest T N A) : Prop :=
  g.Canon cls [g.rhs n] f [] ∧ f.yield = ts

theorem run_enough (hg : g.Sound rank bound) (n : N) (ts : List A) :
    g.run cls (ts.length * (bound + 1) + bound + 1) [g.rhs n] ts ≠ .shallow :=
  run_answers hg (below_bound hg _) (Nat.le_refl _) (Nat.lt_succ_self _)

/-- The parser answers with a tree exactly when it is the tree of the text. -/
theorem parse_eq_tree (hg : g.Sound rank bound) {n : N} {ts : List A} {f : Forest T N A} :
    g.parse cls bound n ts = .tree f ↔ g.Program cls n ts f := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · rename_i f' hr
      cases h
      obtain ⟨hy, hc⟩ := run_sound hg.nonempty hr
      exact ⟨hc, by simpa using hy.symm⟩
    · cases h
    · cases h
    · cases h
  · rintro ⟨hc, rfl⟩
    have hd := run_complete hg hc .start (fuel := f.yield.length * (bound + 1) + bound + 1
      + Forest.depth f) (by omega)
    rw [List.append_nil, run_mono (run_enough hg n f.yield)] at hd
    simp [parse, hd]

/-- A text has one tree at most. -/
theorem Program.unique (hg : g.Sound rank bound) {n : N} {ts : List A} {f f' : Forest T N A}
    (h : g.Program cls n ts f) (h' : g.Program cls n ts f') : f = f' := by
  have := (parse_eq_tree hg).2 h
  rw [(parse_eq_tree hg).2 h'] at this
  cases this
  rfl

/-! ## Where the error is -/

theorem run_rest (hg : g.Sound rank bound) {fuel : Nat} {p : Point T N} {ts rest : List A}
    (h : g.run cls fuel p ts = .stuck rest ∨ ∃ f, g.run cls fuel p ts = .done f rest) :
    rest.length ≤ ts.length := by
  induction fuel generalizing p ts rest with
  | zero => rcases h with h | ⟨f, h⟩ <;> cases h
  | succ fuel ih =>
    rcases h with h | ⟨f, h⟩
    · have stop : ∀ {ts : List A},
          (if p.nullable then Result.done (T := T) (N := N) .nil ts else .stuck ts) = .stuck rest →
          rest.length ≤ ts.length := by
        intro ts h
        split at h <;> cases h
        exact Nat.le_refl _
      cases ts with
      | nil => exact stop h
      | cons a ts =>
        simp only [run] at h
        split at h
        · exact stop h
        · split at h
          · cases h
          · have := ih (.inl h)
            simp only [List.length_cons]
            omega
        · split at h
          · rename_i kids us hk
            have h₁ := ih (.inr ⟨_, hk⟩)
            split at h
            · cases h
            · have := ih (.inl h)
              omega
          · exact ih (.inl h)
    · obtain ⟨rfl, _⟩ := run_sound hg.nonempty h
      simp

/-- What the parser does before a token depends on no token after it. -/
theorem run_local (hg : g.Sound rank bound) {fuel : Nat} {p : Point T N} {a : A} {r r' : List A} :
    ∀ {u v : List A},
      (g.run cls fuel p (u ++ a :: r) = .stuck (v ++ a :: r) →
        g.run cls fuel p (u ++ a :: r') = .stuck (v ++ a :: r'))
      ∧ ∀ f, g.run cls fuel p (u ++ a :: r) = .done f (v ++ a :: r) →
        g.run cls fuel p (u ++ a :: r') = .done f (v ++ a :: r') := by
  induction fuel generalizing p with
  | zero => exact ⟨nofun, nofun⟩
  | succ fuel ih =>
    intro u v
    have cancel : ∀ {u v : List A}, u ++ a :: r = v ++ a :: r → u ++ a :: r' = v ++ a :: r' := by
      intro u v h
      rw [List.append_cancel_right h]
    have short : ∀ {q : Point T N} {ts : List A}, ts.length ≤ r.length → ∀ v : List A,
        g.run cls fuel q ts ≠ .stuck (v ++ a :: r)
          ∧ ∀ f, g.run cls fuel q ts ≠ .done f (v ++ a :: r) := by
      intro q ts hl v
      have key := fun h => run_rest hg (g := g) (cls := cls) (fuel := fuel) (p := q) (ts := ts)
        (rest := v ++ a :: r) h
      simp only [List.length_append, List.length_cons] at key
      exact ⟨fun h => by have := key (.inl h); omega, fun f h => by have := key (.inr ⟨f, h⟩); omega⟩
    cases u with
    | nil =>
      simp only [List.nil_append, run]
      cases hc : g.choose p (cls a) with
      | none =>
        simp only
        split
        · refine ⟨nofun, fun f h => ?_⟩
          simp only [Result.done.injEq] at h ⊢
          exact ⟨h.1, cancel (u := []) h.2⟩
        · refine ⟨fun h => ?_, nofun⟩
          simp only [Result.stuck.injEq] at h ⊢
          exact cancel (u := []) h
      | some s =>
        cases s with
        | term t =>
          simp only
          have := short (q := p.next (.term t)) (Nat.le_refl r.length) v
          constructor
          · intro h
            split at h
            · cases h
            · exact absurd h this.1
          · intro f h
            split at h
            · rename_i hr
              cases h
              exact absurd hr (this.2 _)
            · exact absurd h (this.2 _)
        | node n =>
          simp only
          have inner := ih (p := [g.rhs n]) (u := []) (v := v)
          simp only [List.nil_append] at inner
          cases hr : g.run cls fuel [g.rhs n] (a :: r) with
          | done kids us =>
            have hl : us.length ≤ r.length := by
              obtain ⟨hy, hcanon⟩ := run_sound hg.nonempty hr
              have := List.length_pos_iff.2 (hcanon.yield_ne_nil hg.nonempty)
              have := congrArg List.length hy
              simp only [List.length_cons, List.length_append] at this
              omega
            have := short (q := p.next (.node n)) hl v
            constructor
            · intro h
              simp only at h
              split at h
              · cases h
              · exact absurd h this.1
            · intro f h
              simp only at h
              split at h
              · rename_i hr'
                cases h
                exact absurd hr' (this.2 _)
              · exact absurd h (this.2 _)
          | stuck us =>
            refine ⟨fun h => ?_, nofun⟩
            simp only [Result.stuck.injEq] at h
            subst h
            rw [inner.1 hr]
          | shallow => exact ⟨nofun, nofun⟩
    | cons b u =>
      simp only [List.cons_append, run]
      cases hc : g.choose p (cls b) with
      | none =>
        simp only
        split
        · refine ⟨nofun, fun f h => ?_⟩
          simp only [Result.done.injEq] at h ⊢
          exact ⟨h.1, cancel (u := b :: u) h.2⟩
        · refine ⟨fun h => ?_, nofun⟩
          simp only [Result.stuck.injEq] at h ⊢
          exact cancel (u := b :: u) h
      | some s =>
        cases s with
        | term t =>
          simp only
          have inner := ih (p := p.next (.term t)) (u := u) (v := v)
          cases hr : g.run cls fuel (p.next (.term t)) (u ++ a :: r) with
          | done f' us =>
            refine ⟨nofun, fun f h => ?_⟩
            simp only [Result.done.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [inner.2 _ hr]
          | stuck us =>
            refine ⟨fun h => ?_, nofun⟩
            simp only [Result.stuck.injEq] at h
            subst h
            rw [inner.1 hr]
          | shallow => exact ⟨nofun, nofun⟩
        | node n =>
          simp only
          cases hr : g.run cls fuel [g.rhs n] (b :: (u ++ a :: r)) with
          | done kids us =>
            simp only
            -- The tokens after the first tree still hold `a :: r`, or the answer would be shorter.
            have hsplit : ∀ {w : List A}, w.length ≤ us.length → w = v ++ a :: r →
                ∃ x, us = x ++ a :: r := by
              intro w hl hw
              obtain ⟨hy, _⟩ := run_sound hg.nonempty hr
              have hy : (b :: u) ++ a :: r = kids.yield ++ us := by simpa using hy
              have hlen : (a :: r).length ≤ us.length := by
                rw [hw, List.length_append] at hl
                omega
              rcases List.append_eq_append_iff.1 hy with ⟨z, _, hz⟩ | ⟨z, _, hz⟩
              · refine ⟨[], ?_⟩
                have := congrArg List.length hz
                simp only [List.length_append] at this
                have : z = [] := List.length_eq_zero_iff.1 (by omega)
                subst this
                simpa using hz.symm
              · exact ⟨z, hz⟩
            have outer : ∀ x, us = x ++ a :: r →
                g.run cls fuel [g.rhs n] (b :: (u ++ a :: r')) = .done kids (x ++ a :: r') := by
              rintro x rfl
              have := (ih (p := [g.rhs n]) (u := b :: u) (v := x)).2 kids
              simpa using this (by simpa using hr)
            cases hr₂ : g.run cls fuel (p.next (.node n)) us with
            | done f' ws =>
              refine ⟨nofun, fun f h => ?_⟩
              simp only [Result.done.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨x, rfl⟩ := hsplit (run_rest hg (.inr ⟨_, hr₂⟩)) rfl
              rw [outer x rfl]
              simp only
              rw [(ih (p := p.next (.node n)) (u := x) (v := v)).2 _ hr₂]
            | stuck ws =>
              refine ⟨fun h => ?_, nofun⟩
              simp only [Result.stuck.injEq] at h
              subst h
              obtain ⟨x, rfl⟩ := hsplit (run_rest hg (.inl hr₂)) rfl
              rw [outer x rfl]
              simp only
              rw [(ih (p := p.next (.node n)) (u := x) (v := v)).1 hr₂]
            | shallow => exact ⟨nofun, nofun⟩
          | stuck us =>
            refine ⟨fun h => ?_, nofun⟩
            simp only [Result.stuck.injEq] at h
            subst h
            have := (ih (p := [g.rhs n]) (u := b :: u) (v := v)).1 (by simpa using hr)
            simp only [List.cons_append] at this
            rw [this]
          | shallow => exact ⟨nofun, nofun⟩

/-- An error is at a token from which no text can go on: no tokens that begin with those up to
it, itself among them, are a program (syntax.grammar-errors). -/
theorem parse_eq_error (hg : g.Sound rank bound) {n : N} {u r : List A} {a : A}
    (h : g.parse cls bound n (u ++ a :: r) = .error (a :: r)) (r' : List A)
    (f : Forest T N A) : ¬ g.Program cls n (u ++ a :: r') f := by
  rintro ⟨hc, hy⟩
  have henough := run_enough (cls := cls) hg n (u ++ a :: r)
  have hd := run_complete hg hc .start (fuel := (u ++ a :: r).length * (bound + 1) + bound + 1
    + Forest.depth f) (by omega)
  rw [List.append_nil, hy] at hd
  unfold parse at h
  split at h
  · cases h
  · rename_i f' rest hne hr
    cases h
    have := (run_local hg (u := u) (v := []) (r' := r')).2 f' (by
      rw [run_mono henough (Forest.depth f)]; exact hr)
    rw [hd] at this
    cases this
  · rename_i rest hr
    cases h
    have := (run_local hg (u := u) (v := []) (r' := r')).1 (by
      rw [run_mono henough (Forest.depth f)]; exact hr)
    rw [hd] at this
    cases this
  · rename_i hr
    exact henough hr

/-- An error at the end of the text says that the text itself is no program. -/
theorem parse_eq_error_end (hg : g.Sound rank bound) {n : N} {ts rest : List A}
    (h : g.parse cls bound n ts = .error rest) (f : Forest T N A) : ¬ g.Program cls n ts f := by
  intro hp
  rw [(parse_eq_tree hg).2 hp] at h
  cases h

end Stilt.Grammar.Grammar
