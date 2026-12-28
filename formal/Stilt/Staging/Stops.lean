import Stilt.Staging.Matching

/-!
# Where matching stops

A use that no arm matches is E0222, at the furthest token that any arm reached (macros.matching).
`stopsAll` lists every place where matching a pattern can't go on, with what it wants there: in a
round that a repetition then leaves too, since the arm reached those tokens. A place is what is left
of the use from its token on, so the furthest is the one with the fewest tokens left.

* `stops_expect`: at each stop, the tokens before it match the pattern as far as it got, what it
  wants comes next in the pattern, and that isn't what stands there.
* `stops_of_none`: a pattern that keeps the rules of macros.pattern-checks and doesn't match has a
  stop, so there is always a token to report. A repetition that holds nothing would break it: `$()+`
  matches no use and wants no token.
-/

namespace Stilt.Staging

/-! ## Tokens in a row -/

/-- A token of a use as it is written, the delimiters of its groups among them. -/
inductive Flat where
  | tok (t : Tok)
  | opener (d : Delim)
  | closer (d : Delim)
  deriving DecidableEq, Repr

mutual

def Tree.flat : Tree → List Flat
  | .tok t => [.tok t]
  | .group d ts => .opener d :: (flatAll ts ++ [.closer d])

def flatAll : List Tree → List Flat
  | [] => []
  | t :: ts => t.flat ++ flatAll ts

end

theorem flatAll_append : ∀ a b : List Tree, flatAll (a ++ b) = flatAll a ++ flatAll b
  | [], _ => rfl
  | t :: a, b => by simp [flatAll, flatAll_append a b]

/-- What may stand after the contents of a group: nothing, or its closing delimiter. -/
def Closed (e : List Flat) : Prop := ∀ f ∈ e.head?, ∃ d, f = .closer d

theorem Closed.closer (d : Delim) (e : List Flat) : Closed (.closer d :: e) := by
  rintro f ⟨⟩; exact ⟨d, rfl⟩

/-- Balanced tokens at the start of a group's contents are some of its first trees. -/
theorem flat_prefix (n : Nat) : ∀ (a b : List Tree) (r e : List Flat), (flatAll a ++ r).length ≤ n → Closed e →
    flatAll a ++ r = flatAll b ++ e → ∃ c, b = a ++ c := by
  induction n with
  | zero =>
    intro a b r e hn he h
    rcases a with _ | ⟨⟨t⟩ | ⟨d, us⟩, a⟩
    · exact ⟨b, rfl⟩
    all_goals simp [flatAll, Tree.flat] at hn
  | succ n ih =>
    intro a b r e hn he h
    rcases a with _ | ⟨⟨t⟩ | ⟨d, us⟩, a⟩
    · exact ⟨b, rfl⟩
    · rcases b with _ | ⟨⟨t'⟩ | ⟨d', vs⟩, b⟩
      · simp only [flatAll, Tree.flat, List.cons_append, List.nil_append] at h
        obtain ⟨d, hd⟩ := he (.tok t) (by rw [← h]; rfl)
        cases hd
      · simp only [flatAll, Tree.flat, List.cons_append, List.nil_append, List.cons.injEq, Flat.tok.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨c, rfl⟩ := ih a b r e (by simp [flatAll, Tree.flat] at hn ⊢; omega) he h
        exact ⟨c, rfl⟩
      · simp [flatAll, Tree.flat] at h
    · rcases b with _ | ⟨⟨t'⟩ | ⟨d', vs⟩, b⟩
      · simp only [flatAll, Tree.flat, List.cons_append, List.nil_append] at h
        obtain ⟨d, hd⟩ := he (.opener _) (by rw [← h]; rfl)
        cases hd
      · simp [flatAll, Tree.flat] at h
      · simp only [flatAll, Tree.flat, List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq,
          Flat.opener.injEq] at h
        obtain ⟨rfl, h⟩ := h
        simp only [flatAll, Tree.flat, List.cons_append, List.append_assoc, List.nil_append, List.length_cons] at hn
        -- Each group's contents begin with the other's, so they are the same.
        obtain ⟨c, hc⟩ := ih us vs _ _ (by omega) (.closer _ _) h
        obtain ⟨c', hc'⟩ := ih vs us _ _ (by rw [← h]; omega) (.closer _ _) h.symm
        have hl := congrArg List.length hc
        have hl' := congrArg List.length hc'
        simp only [List.length_append] at hl hl'
        have hz : c = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hz
        rw [List.append_nil] at hc
        subst hc
        have h := List.append_cancel_left h
        simp only [List.cons.injEq, true_and] at h
        obtain ⟨c, rfl⟩ := ih a b r e (by simp only [List.length_append, List.length_cons] at hn ⊢; omega) he h
        exact ⟨c, rfl⟩

/-! ## Stops -/

/-- What an arm wants where it stops: a token, a form of a kind, a block after its group, or the end of
the use. -/
inductive Want where
  | tok (t : Tok)
  | opener (d : Delim)
  | closer (d : Delim)
  | form (k : Kind)
  | trailing
  | done
  deriving DecidableEq, Repr

/-- A place in a use, as what is left of it, and what an arm wants there. -/
abbrev Stop := List Flat × Want

section

variable (G : Grammar)

/-- Whether what is wanted stands at the start of what is left. A block after the group is wanted at
the group's last token. -/
def Want.Stands : Want → List Flat → Prop
  | .tok t, r => r.head? = some (.tok t)
  | .opener d, r => r.head? = some (.opener d)
  | .closer d, r => r.head? = some (.closer d)
  | .form k, r => ∃ a r', r = flatAll a ++ r' ∧ G.accepts k a = true
  | .trailing, r => 1 < r.length
  | .done, r => r = []

/-- The stops of a repetition's rounds, the round that it leaves among them. -/
def roundStops (step : List Tree → Option (List Found × List Tree)) (stops : List Tree → List Stop)
    (sep : Option Tok) : Nat → Bool → List Tree → List Stop
  | 0, _, _ => []
  | n + 1, first, ts =>
    match roundStart sep first ts with
    | none => []
    | some start => stops start ++
      match step start with
      | none => []
      | some (_, rest) => if rest.length < start.length then roundStops step stops sep n false rest else []

mutual

/-- The stops of a matcher over a group's contents, `e` being what follows them in the use. -/
def Matcher.stops : Matcher → List Flat → List Tree → List Stop
  | .tok t, e, ts => if ((Matcher.tok t).run G ts).isSome then [] else [(flatAll ts ++ e, .tok t)]
  | .group d ms, e, .group d' us :: ts =>
    if d = d' then
      let e' := .closer d :: (flatAll ts ++ e)
      stopsAll ms e' us ++
        match runAll G ms us with
        | some (_, t :: left) => [(flatAll (t :: left) ++ e', .closer d)]
        | _ => []
    else [(flatAll (.group d' us :: ts) ++ e, .opener d)]
  | .group d _, e, ts => [(flatAll ts ++ e, .opener d)]
  | .frag _ k, e, ts => if (G.longest k ts).isSome then [] else [(flatAll ts ++ e, .form k)]
  | .rep ms sep _, e, ts => roundStops (runAll G ms) (stopsAll ms e) sep (ts.length + 1) true ts

/-- The stops of matchers one after another, up to the one that doesn't match. -/
def stopsAll : List Matcher → List Flat → List Tree → List Stop
  | [], _, _ => []
  | m :: ms, e, ts => m.stops e ts ++
    match m.run G ts with
    | none => []
    | some (_, rest) => stopsAll ms e rest

end

/-- `Expects ms pre w`: the tokens `pre` match the matchers as far as they go, and `w` is what comes
next in the pattern. -/
inductive Expects : List Matcher → List Flat → Want → Prop
  | tok {t : Tok} {ms : List Matcher} : Expects (.tok t :: ms) [] (.tok t)
  | opener {d : Delim} {us ms : List Matcher} : Expects (.group d us :: ms) [] (.opener d)
  | form {x : String} {k : Kind} {ms : List Matcher} : Expects (.frag x k :: ms) [] (.form k)
  | inside {d : Delim} {us ms : List Matcher} {pre : List Flat} {w : Want} :
      Expects us pre w → Expects (.group d us :: ms) (.opener d :: pre) w
  | closer {d : Delim} {us ms : List Matcher} {a : List Tree} {fs : List Found} :
      FitsAll G us a fs → Expects (.group d us :: ms) (.opener d :: flatAll a) (.closer d)
  | round {us ms : List Matcher} {sep : Option Tok} {plus : Bool} {a : List Tree} {rs : List (List Found)}
      {pre : List Flat} {w : Want} : Rounds G us sep a rs → Expects us pre w →
      Expects (.rep us sep plus :: ms) (flatAll (if rs.isEmpty then [] else a ++ sepTrees sep) ++ pre) w
  | next {m : Matcher} {ms : List Matcher} {a : List Tree} {f : Found} {pre : List Flat} {w : Want} :
      Fits G m a f → Expects ms pre w → Expects (m :: ms) (flatAll a ++ pre) w

end

variable {G : Grammar}

/-! ## What is wanted isn't there -/

/-- A stop of a pattern over `l`: the pattern takes the tokens before it, and wants what isn't there. -/
def Sound (G : Grammar) (ms : List Matcher) (l : List Flat) (s : Stop) : Prop :=
  ∃ pre, l = pre ++ s.1 ∧ Expects G ms pre s.2 ∧ ¬s.2.Stands G s.1

theorem head_closed {e : List Flat} (he : Closed e) {f : Flat} (hf : ∀ d, f ≠ .closer d) :
    e.head? ≠ some f := fun h => by
  obtain ⟨d, hd⟩ := he f h
  exact hf d hd

theorem roundStops_sound {us : List Matcher} {sep : Option Tok} {e : List Flat}
    (hs : ∀ ts, ∀ s ∈ stopsAll G us e ts, Sound G us (flatAll ts ++ e) s) :
    ∀ (n : Nat) (first : Bool) (ts : List Tree), ∀ s ∈ roundStops (runAll G us) (stopsAll G us e) sep n first ts,
      ∃ a rs pre, Rounds G us sep a rs ∧ Expects G us pre s.2 ∧ ¬s.2.Stands G s.1 ∧
        flatAll ts ++ e = flatAll ((if first then [] else sepTrees sep) ++
          (if rs.isEmpty then [] else a ++ sepTrees sep)) ++ (pre ++ s.1) := by
  intro n
  induction n with
  | zero => intro first ts s h; simp [roundStops] at h
  | succ n ih =>
    intro first ts s h
    unfold roundStops at h
    split at h
    · simp at h
    · rename_i start hstart
      rw [roundStart_eq hstart]
      replace h := List.mem_append.1 h
      rcases h with h | h
      · obtain ⟨pre, hl, hx, hn⟩ := hs start s h
        exact ⟨[], [], pre, .nil, hx, hn, by simp [flatAll_append, hl]⟩
      · split at h
        · simp at h
        · rename_i fs rest hr
          split at h
          · obtain ⟨a, rfl, ha⟩ := runAll_fits us hr
            obtain ⟨b, rs, pre, hb, hx, hn, hl⟩ := ih false rest s h
            cases rs with
            | nil =>
              refine ⟨a, [fs], pre, .last ha, hx, hn, ?_⟩
              simp only [Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true, List.append_nil] at hl
              simp [flatAll_append, hl]
            | cons r rs =>
              refine ⟨a ++ (sepTrees sep ++ b), fs :: r :: rs, pre, .cons ha hb, hx, hn, ?_⟩
              simp only [Bool.false_eq_true, ite_false, List.isEmpty_cons] at hl
              simp [flatAll_append, hl]
          · simp at h

mutual

theorem Matcher.stops_sound : ∀ (m : Matcher) (ms : List Matcher) {e : List Flat} (ts : List Tree), Closed e →
    ∀ s ∈ m.stops G e ts, Sound G (m :: ms) (flatAll ts ++ e) s
  | .tok t, ms, e, ts, he, s, h => by
    simp only [Matcher.stops] at h
    split at h
    · simp at h
    · rename_i hr
      cases List.mem_singleton.1 h
      refine ⟨[], rfl, .tok, fun hh => ?_⟩
      rcases ts with _ | ⟨⟨t'⟩ | ⟨d, us⟩, ts⟩
      · exact head_closed he (by simp) hh
      · simp only [Want.Stands, flatAll, Tree.flat, List.cons_append, List.head?_cons, Option.some.injEq, Flat.tok.injEq] at hh
        subst hh
        simp [Matcher.run] at hr
      · simp [Want.Stands, flatAll, Tree.flat] at hh
  | .group d us, ms, e, ts, he, s, h => by
    rcases ts with _ | ⟨⟨t'⟩ | ⟨d', vs⟩, ts⟩
    · cases List.mem_singleton.1 h
      exact ⟨[], rfl, .opener, head_closed he (by simp)⟩
    · cases List.mem_singleton.1 h
      exact ⟨[], rfl, .opener, by simp [Want.Stands, flatAll, Tree.flat]⟩
    · simp only [Matcher.stops] at h
      split at h
      · rename_i hd
        subst hd
        rcases List.mem_append.1 h with h | h
        · obtain ⟨pre, hl, hx, hn⟩ := stopsAll_sound us vs (.closer _ _) s h
          exact ⟨.opener d :: pre, by simp [flatAll, Tree.flat, ← hl], .inside hx, hn⟩
        · split at h
          · rename_i t left hr
            cases List.mem_singleton.1 h
            obtain ⟨a, rfl, ha⟩ := runAll_fits us hr
            refine ⟨.opener d :: flatAll a, by simp [flatAll, Tree.flat, flatAll_append], .closer ha, ?_⟩
            cases t <;> simp [Want.Stands, flatAll, Tree.flat]
          · simp at h
      · rename_i hd
        cases List.mem_singleton.1 h
        exact ⟨[], rfl, .opener, by simpa [Want.Stands, flatAll, Tree.flat] using Ne.symm hd⟩
  | .frag x k, ms, e, ts, he, s, h => by
    simp only [Matcher.stops] at h
    split at h
    · simp at h
    · rename_i hr
      cases List.mem_singleton.1 h
      refine ⟨[], rfl, .form, ?_⟩
      rintro ⟨a, r, hl, ha⟩
      obtain ⟨c, rfl⟩ := flat_prefix _ a ts r e (Nat.le_refl _) he hl.symm
      obtain ⟨n, hn⟩ := G.longest_isSome (r := c) ha
      simp [hn] at hr
  | .rep us sep plus, ms, e, ts, he, s, h => by
    simp only [Matcher.stops] at h
    obtain ⟨a, rs, pre, ha, hx, hn, hl⟩ := roundStops_sound (fun ts => stopsAll_sound us ts he) _ _ _ s h
    exact ⟨_, by simpa using hl, .round ha hx, hn⟩

/-- **An arm stops where what it wants isn't there** (macros.matching): the tokens before a stop match
the pattern as far as it got, what is wanted comes next in it, and doesn't stand at the stop. -/
theorem stopsAll_sound : ∀ (ms : List Matcher) {e : List Flat} (ts : List Tree), Closed e →
    ∀ s ∈ stopsAll G ms e ts, Sound G ms (flatAll ts ++ e) s
  | [], _, _, _, s, h => by simp [stopsAll] at h
  | m :: ms, e, ts, he, s, h => by
    rw [stopsAll, List.mem_append] at h
    rcases h with h | h
    · exact Matcher.stops_sound m ms ts he s h
    · split at h
      · simp at h
      · rename_i f rest hr
        obtain ⟨a, rfl, ha⟩ := Matcher.run_fits m hr
        obtain ⟨pre, hl, hx, hn⟩ := stopsAll_sound ms rest he s h
        exact ⟨flatAll a ++ pre, by simp [flatAll_append, hl], .next ha hx, hn⟩

end

/-! ## There is always a stop -/

theorem rounds_length {us : List Matcher} {sep : Option Tok} (n : Nat) (first : Bool) (ts : List Tree) :
    (rounds (runAll G us) sep n first ts).2.length ≤ ts.length := by
  obtain ⟨a, -, h⟩ := rounds_fits (G := G) (sep := sep) (fun ts fs rest => runAll_fits us) n first ts _ _ rfl
  have := congrArg List.length h
  rw [List.length_append] at this
  omega

/-- A repetition that takes nothing stopped in its first round, when it holds a matcher. -/
theorem rep_stops {us : List Matcher} {sep : Option Tok} {ts : List Tree} {e : List Flat}
    (hs : (∀ fs rest, runAll G us ts = some (fs, rest) → rest.length = ts.length) → stopsAll G us e ts ≠ [])
    (h : (rounds (runAll G us) sep ts.length true ts).1 = [] ∨
      (rounds (runAll G us) sep ts.length true ts).2.length = ts.length) :
    roundStops (runAll G us) (stopsAll G us e) sep (ts.length + 1) true ts ≠ [] := by
  simp only [roundStops, roundStart, ite_true]
  refine fun hnil => hs (fun fs rest hr => ?_) (List.append_eq_nil_iff.1 hnil).1
  obtain ⟨a, ha, -⟩ := runAll_fits us hr
  have hle := congrArg List.length ha
  rw [List.length_append] at hle
  refine Classical.byContradiction fun hne => ?_
  have hlt : rest.length < ts.length := by omega
  -- The round took a token, so the repetition did.
  cases hn : ts.length with
  | zero => omega
  | succ n =>
    rw [hn] at h
    simp only [rounds, roundStart, ite_true, hr, hlt, reduceCtorEq, false_or] at h
    have := rounds_length (G := G) (us := us) (sep := sep) n false rest
    omega

mutual

theorem Matcher.stops_of_none : ∀ (m : Matcher) {next : Bool} {e : List Flat} {ts : List Tree}, m.check next = true →
    (∀ f rest, m.run G ts = some (f, rest) → rest.length = ts.length) → m.stops G e ts ≠ []
  | .tok t, next, e, ts, hc, h => by
    simp only [Matcher.stops]
    split
    · rename_i hr
      obtain ⟨⟨f, rest⟩, hr⟩ := Option.isSome_iff_exists.1 hr
      have hl := h f rest hr
      obtain ⟨a, rfl, ha⟩ := Matcher.run_fits _ hr
      cases ha
      simp at hl
    · simp
  | .group d us, next, e, ts, hc, h => by
    rcases ts with _ | ⟨⟨t'⟩ | ⟨d', vs⟩, ts⟩
    · simp [Matcher.stops]
    · simp [Matcher.stops]
    · simp only [Matcher.stops]
      split
      · rename_i hd
        subst hd
        cases hr : runAll G us vs with
        | none =>
          refine fun hnil => stopsAll_of_none us (by simpa [Matcher.check] using hc) ?_ ?_ (List.append_eq_nil_iff.1 hnil).1
          · rintro rfl; simp [runAll] at hr
          · intro fs rest hr'; rw [hr] at hr'; cases hr'
        | some p =>
          obtain ⟨fs, _ | ⟨t, left⟩⟩ := p
          · have := h (.group fs) ts (by simp [Matcher.run, hr])
            simp at this
          · simp
      · simp
  | .frag x k, next, e, ts, hc, h => by
    simp only [Matcher.stops]
    split
    · rename_i hr
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hr
      have hl := h _ _ (by simp only [Matcher.run, hn, Option.map_some]; rfl)
      have ha := (Grammar.longest_some hn).1
      have hz : ts.take n = [] := by
        rw [List.length_drop] at hl
        rw [List.take_eq_nil_iff, ← List.length_eq_zero_iff]
        omega
      rw [hz, G.accepts_nil] at ha
      cases ha
    · simp
  | .rep us sep plus, next, e, ts, hc, h => by
    simp only [Matcher.check, Bool.and_eq_true] at hc
    have hus : us ≠ [] := by rintro rfl; simp [namesAll] at hc
    simp only [Matcher.stops]
    refine rep_stops (stopsAll_of_none us hc.2 hus) ?_
    refine Classical.byContradiction fun hno => ?_
    rw [not_or] at hno
    refine hno.2 (h (.rep (rounds (runAll G us) sep ts.length true ts).1) _ ?_)
    simp only [Matcher.run]
    rw [ite_eq_right (by simp [hno.1])]

/-- **A pattern that doesn't match has a stop** (macros.matching), and so has one that takes no token:
with a matcher in it, and the rules of macros.pattern-checks kept. -/
theorem stopsAll_of_none : ∀ (ms : List Matcher) {after : Bool} {e : List Flat} {ts : List Tree}, checkAll after ms = true →
    ms ≠ [] → (∀ fs rest, runAll G ms ts = some (fs, rest) → rest.length = ts.length) → stopsAll G ms e ts ≠ []
  | [], _, _, _, _, hne, _ => absurd rfl hne
  | m :: ms, after, e, ts, hc, _, h => by
    simp only [checkAll, Bool.and_eq_true] at hc
    rw [stopsAll]
    refine fun hnil => ?_
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 hnil
    refine Matcher.stops_of_none m hc.1 (fun f rest hr => ?_) h₁
    obtain ⟨a, ha, -⟩ := Matcher.run_fits m hr
    have hle := congrArg List.length ha
    rw [List.length_append] at hle
    refine Classical.byContradiction fun hne => ?_
    simp only [hr] at h₂
    cases hrest : runAll G ms rest with
    | none =>
      refine stopsAll_of_none ms hc.2 ?_ (fun fs rest' hr' => ?_) h₂
      · rintro rfl; simp [runAll] at hrest
      · rw [hrest] at hr'; cases hr'
    | some p =>
      obtain ⟨b, hb, -⟩ := runAll_fits ms hrest
      have hlb := congrArg List.length hb
      rw [List.length_append] at hlb
      have := h (f :: p.1) p.2 (by simp [runAll, hr, hrest])
      omega

end

end Stilt.Staging
