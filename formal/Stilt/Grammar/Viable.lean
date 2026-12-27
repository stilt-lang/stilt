import Stilt.Grammar.Check
import Stilt.Grammar.Map

/-!
# The tokens before an error go on to a program

`parse_eq_error` says that no program goes on with the token that an error is at. This is
the other half: the tokens before it do go on to a program. Each point has a word that
finishes its production, and each name has a set of tokens that end it wherever it can
end. `Ways` says what these must satisfy, and `ways` checks it at every point.
-/

namespace Stilt.Grammar.Grammar

variable {T N A : Type} [DecidableEq T] [DecidableEq N]

/-- `enders n` holds tokens that end `n` wherever it can end, and `word m p` finishes the
production of `m` from the point `p`. -/
structure Ways (g : Grammar T N) (enders : N → Nat) (word : N → Point T N → List Nat) : Prop where
  ends : ∀ m p, g.Reach m p → p.nullable → ∀ c, (enders m).testBit c → g.Ends p c
  /-- What ends a name ends the names that it ends with. -/
  last : ∀ m p, g.Reach m p → ∀ n, .node n ∈ p.heads → (p.next (.node n)).nullable →
    ∀ c, (enders m).testBit c → (enders n).testBit c
  /-- The word after a name begins with a token that ends it. -/
  inside : ∀ m p, g.Reach m p → ∀ n, .node n ∈ p.heads → (p.next (.node n)).nullable = false →
    ∃ c w, word m (p.next (.node n)) = c :: w ∧ (enders n).testBit c
  finish : ∀ m p, g.Reach m p → p.nullable = false →
    ∃ f, g.Canon id p f [] ∧ f.yield = word m p
  /-- `first` holds no more than the classes of first tokens. -/
  start : ∀ n c, (g.first n).testBit c → ¬ g.Ends [g.rhs n] c

variable {g : Grammar T N} {cls : A → Nat} {rank : N → Nat} {bound : Nat}
variable {enders : N → Nat} {word : N → Point T N → List Nat}

/-- Only the first token after a production matters to its trees. -/
theorem Canon.head {p : Point T N} {f : Forest T N A} {rest rest' : List A}
    (h : g.Canon cls p f rest) (he : rest.head? = rest'.head?) : g.Canon cls p f rest' := by
  induction h generalizing rest' with
  | nil hn hs => exact .nil hn (he ▸ hs)
  | leaf ht _ ih => exact .leaf ht (ih he)
  | @node p n kids f rest ht _ _ ihk ihf =>
    refine .node ht (ihk ?_) (ihf he)
    cases f.yield with
    | nil => exact he
    | cons a v => rfl

/-- Only the classes of the tokens matter. -/
theorem Canon.congr {cls' : A → Nat} {p : Point T N} {f : Forest T N A} {rest : List A}
    (h : g.Canon cls p f rest) (he : ∀ a ∈ f.yield ++ rest, cls' a = cls a) :
    g.Canon cls' p f rest := by
  induction h with
  | nil hn hs =>
    refine .nil hn fun a ha => ?_
    rw [he a (List.mem_of_mem_head? (by simpa [Forest.yield] using ha))]
    exact hs a ha
  | @leaf p t a f rest ht _ ih =>
    refine .leaf (he a List.mem_cons_self ▸ ht) (ih fun b hb => he b (List.mem_cons_of_mem _ hb))
  | @node p n kids f rest ht _ _ ihk ihf =>
    refine .node (fun a ha => ?_) (ihk fun b hb => he b (by simpa [Forest.yield] using hb))
      (ihf fun b hb => he b ?_)
    · rw [he a (by simp [Forest.yield, List.mem_of_mem_head? ha])]
      exact ht a ha
    · rw [Forest.yield, List.append_assoc]
      exact List.mem_append_right _ hb

theorem Canon.nullable_of_yield (hn : ∀ n, (g.rhs n).nullable = false) {p : Point T N}
    {f : Forest T N A} {rest : List A} (h : g.Canon cls p f rest) (hy : f.yield = []) :
    p.nullable := by
  cases h with
  | nil hp _ => exact hp
  | leaf _ _ => cases hy
  | node _ hk _ => exact absurd (List.append_eq_nil_iff.1 hy).1 (hk.yield_ne_nil hn)

/-- Trees stay the parser's before the end, and before any token that ends their name. -/
theorem Canon.retarget (hg : g.Sound rank bound) (hw : g.Ways enders word) {m : N} {p : Point T N}
    {f : Forest T N A} {rest rest' : List A} (h : g.Canon cls p f rest) (hp : g.Reach m p)
    (hr : ∀ a, rest'.head? = some a → (enders m).testBit (cls a)) : g.Canon cls p f rest' := by
  induction h generalizing m rest' with
  | @nil p _ hn _ => exact .nil hn fun a ha => hw.ends m p hp hn _ (hr a ha)
  | leaf ht _ ih => exact .leaf ht (ih (hp.step ht.1) hr)
  | @node p n kids f rest ht hk hf ihk ihf =>
    obtain ⟨a, v, hv⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil hg.nonempty)
    have hm := (ht a (by rw [hv]; rfl)).1
    refine .node ht ?_ (ihf (hp.step hm) hr)
    cases hy : f.yield with
    | nil =>
      have hq := hf.nullable_of_yield hg.nonempty hy
      exact ihk .start fun a ha => hw.last m p hp n hm hq _ (hr a (by simpa using ha))
    | cons b w =>
      rw [hy] at hk
      exact hk.head rfl

/-- A finished production, from a point that can't end yet. -/
theorem Ways.finished (hw : g.Ways enders word) {tok : Nat → A} (ht : ∀ m p, ∀ c ∈ word m p, cls (tok c) = c)
    {m : N} {p : Point T N} (hp : g.Reach m p) (hn : p.nullable = false) :
    ∃ f, g.Canon cls p f [] ∧ f.yield = (word m p).map tok := by
  obtain ⟨f, hc, hy⟩ := hw.finish m p hp hn
  refine ⟨f.map tok, (hc.congr fun c hm => ?_ : g.Canon (cls ∘ tok) p f []).map, ?_⟩
  · exact ht m p c (by simpa [hy] using hm)
  · rw [Forest.yield_map, hy]

/-- Where the parser is stuck, the tokens it has read since `p` go on to the end of the
production. -/
theorem run_viable (hg : g.Sound rank bound) (hw : g.Ways enders word) {tok : Nat → A}
    (ht : ∀ m p, ∀ c ∈ word m p, cls (tok c) = c) {fuel : Nat} {m : N} {p : Point T N} {ts rest : List A}
    (h : g.run cls fuel p ts = .stuck rest) (hp : g.Reach m p) :
    ∃ us v f, ts = us ++ rest ∧ g.Canon cls p f [] ∧ f.yield = us ++ v ∧
      (us = [] → p.nullable = false ∧ v = (word m p).map tok ∧
        ∀ a, rest.head? = some a → g.Ends p (cls a)) := by
  induction fuel generalizing m p ts rest with
  | zero => cases h
  | succ fuel ih =>
    have stop : ∀ {ts : List A}, (∀ a, ts.head? = some a → g.Ends p (cls a)) →
        (if p.nullable then Result.done (T := T) (N := N) .nil ts else .stuck ts) = .stuck rest →
        ∃ us v f, ts = us ++ rest ∧ g.Canon cls p f [] ∧ f.yield = us ++ v ∧
          (us = [] → p.nullable = false ∧ v = (word m p).map tok ∧
            ∀ a, rest.head? = some a → g.Ends p (cls a)) := by
      intro ts he h
      split at h
      · cases h
      · rename_i hn
        cases h
        have hn : p.nullable = false := by simpa using hn
        obtain ⟨f, hc, hy⟩ := hw.finished ht hp hn
        exact ⟨[], _, f, rfl, hc, hy, fun _ => ⟨hn, rfl, he⟩⟩
    cases ts with
    | nil => exact stop (by simp) h
    | cons a ts =>
      simp only [run] at h
      split at h
      · rename_i hc
        refine stop (fun b hb => ?_) h
        cases hb
        exact choose_eq_none.1 hc
      · rename_i t hc
        have hs := choose_takes hc
        split at h
        · cases h
        · obtain ⟨us, v, f, rfl, hf, hy, _⟩ := ih h (hp.step hs.1)
          exact ⟨a :: us, v, .leaf t a f, rfl, .leaf hs hf, by simp [Forest.yield, hy], nofun⟩
      · rename_i n hc
        have hs := choose_takes hc
        -- The trees after `n`, whose first token ends it.
        split at h
        · rename_i kids ts' hk
          obtain ⟨hts, hk⟩ := run_sound hg.nonempty hk
          obtain ⟨b, w, hb⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil hg.nonempty)
          have hab : b = a := by rw [hb] at hts; cases hts; rfl
          split at h
          · cases h
          · obtain ⟨us, v, f, rfl, hf, hy, hu⟩ := ih h (hp.step hs.1)
            refine ⟨kids.yield ++ us, v, .node n kids f, by rw [hts, List.append_assoc], .node ?_ ?_ hf,
              by simp [Forest.yield, hy], by simp [hb]⟩
            · intro c hc
              rw [hb] at hc
              cases hc
              exact hab ▸ hs
            · cases us with
              | cons c us => exact hk.head (by simp [hy])
              | nil =>
                obtain ⟨hn, rfl, _⟩ := hu rfl
                obtain ⟨c, w, hw', hc⟩ := hw.inside m p hp n hs.1 hn
                refine hk.retarget hg hw .start fun d hd => ?_
                simp only [hy, hw', List.map_cons, List.nil_append, List.cons_append,
                  List.head?_cons, Option.some.injEq] at hd
                rw [← hd, ht m _ c (by rw [hw']; exact List.mem_cons_self)]
                exact hc
        · obtain ⟨us, v, kids, hts, hk, hy, hu⟩ := ih h .start
          have hne : us ≠ [] := by
            intro he
            obtain ⟨_, _, hu⟩ := hu he
            refine hw.start n _ hs.2.1 (hu a ?_)
            rw [he, List.nil_append] at hts
            rw [← hts]
            rfl
          have ha : ∀ c, kids.yield.head? = some c → g.Takes p (.node n) (cls c) := by
            intro c hc
            cases us with
            | nil => exact absurd rfl hne
            | cons b us =>
              cases hts
              rw [hy] at hc
              cases hc
              exact hs
          cases hn : (p.next (.node n)).nullable with
          | true =>
            exact ⟨us, v, .node n kids .nil, hts, .node ha hk (.nil hn (by simp)),
              by simp [Forest.yield, hy], fun he => absurd he hne⟩
          | false =>
            obtain ⟨f, hf, hfy⟩ := hw.finished ht (hp.step hs.1) hn
            obtain ⟨c, w, hw', hc⟩ := hw.inside m p hp n hs.1 hn
            refine ⟨us, v ++ f.yield, .node n kids f, hts, .node ha ?_ hf,
              by simp [Forest.yield, hy], fun he => absurd he hne⟩
            refine hk.retarget hg hw .start fun d hd => ?_
            simp only [hfy, hw', List.map_cons, List.cons_append, List.head?_cons,
              Option.some.injEq] at hd
            rw [← hd, ht m _ c (by rw [hw']; exact List.mem_cons_self)]
            exact hc

/-- The tokens before an error go on to a program. -/
theorem parse_viable (hg : g.Sound rank bound) (hw : g.Ways enders word) {tok : Nat → A}
    (ht : ∀ m p, ∀ c ∈ word m p, cls (tok c) = c) {n : N} {ts rest : List A}
    (h : g.parse cls bound n ts = .error rest) :
    ∃ us v f, ts = us ++ rest ∧ g.Program cls n (us ++ v) f := by
  unfold parse at h
  split at h
  · cases h
  · rename_i hr
    cases h
    obtain ⟨hy, hc⟩ := run_sound hg.nonempty hr
    exact ⟨_, [], _, hy, hc.retarget hg hw .start (by simp), by simp⟩
  · rename_i rest' hr
    cases h
    obtain ⟨us, v, f, rfl, hc, hy, _⟩ := run_viable hg hw ht hr .start
    exact ⟨us, v, f, rfl, hc, hy⟩
  · rename_i hr
    exact absurd hr (run_enough hg n ts)

end Stilt.Grammar.Grammar
