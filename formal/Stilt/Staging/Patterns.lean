import Stilt.Staging.Tokens

/-!
# Patterns, and the ways a use fits one

A pattern macro's pattern is a list of matchers (macros.patterns). `Fits` says that some way of
splitting the tokens fits a matcher, with no choice made: a fragment takes any form of its
kind, a repetition any number of rounds. The rules of macros.pattern-checks (`checkAll`) are
then what makes the split no choice: two ways of fitting that run each repetition the same
number of times are one (`split_unique`). The examples of `Stilt.Staging.SmallGrammar` show
patterns that break the rules and fit in two ways.
-/

namespace Stilt.Staging

/-- A matcher (macros.patterns). A repetition has a separator, `,` or `;`, or none, and runs
once or more when `plus` holds. -/
inductive Matcher where
  | tok (t : Tok)
  | group (d : Delim) (ms : List Matcher)
  | frag (name : String) (kind : Kind)
  | rep (ms : List Matcher) (sep : Option Tok) (plus : Bool)
  deriving Repr

/-- What a matcher matched: a group's parts, a fragment's form, a repetition's rounds. -/
inductive Found where
  | tok
  | group (parts : List Found)
  | frag (name : String) (kind : Kind) (trees : List Tree)
  | rep (rounds : List (List Found))
  deriving Repr

/-! ## The checks of a pattern -/

mutual

/-- The fragments a matcher names, in order. -/
def Matcher.names : Matcher → List String
  | .tok _ => []
  | .group _ ms | .rep ms _ _ => namesAll ms
  | .frag x _ => [x]

/-- The fragments matchers name, in order. -/
def namesAll : List Matcher → List String
  | [] => []
  | m :: ms => m.names ++ namesAll ms

end

/-- Whether a matcher is a token that ends an open fragment. -/
def Matcher.isStop : Matcher → Bool
  | .tok t => t.isStop
  | _ => false

/-- Whether what comes after a matcher, when `ms` follow it in its group, always ends an open
fragment; `after` says so of what follows `ms`. A repetition is followed as its first matcher
says and, when it may run no round, as what follows it says (macros.pattern-checks). -/
def follows : List Matcher → Bool → Bool
  | [], after => after
  | .rep (m :: _) _ plus :: rest, after => m.isStop && (plus || follows rest after)
  | m :: _, _ => m.isStop

mutual

/-- The rules of macros.pattern-checks on a matcher, `next` telling whether what follows it
always ends an open fragment. -/
def Matcher.check (next : Bool) : Matcher → Bool
  | .tok _ => true
  | .group _ ms => checkAll true ms
  | .frag _ k => !k.isOpen || next
  | .rep ms sep _ =>
    !(namesAll ms).isEmpty && sep.all Tok.isStop &&
      checkAll ((sep.isSome || follows ms true) && next) ms

/-- The rules on the matchers of a group, or of a round. -/
def checkAll (after : Bool) : List Matcher → Bool
  | [] => true
  | m :: ms => m.check (follows ms after) && checkAll after ms

end

/-! ## The ways to fit -/

/-- The tokens of a separator. -/
def sepTrees : Option Tok → List Tree
  | some t => [.tok t]
  | none => []

section

variable (G : Grammar)

mutual

/-- Some way of splitting the trees fits the matcher (macros.patterns). -/
inductive Fits : Matcher → List Tree → Found → Prop
  | tok {t : Tok} : Fits (.tok t) [.tok t] .tok
  | group {d : Delim} {ms : List Matcher} {ts : List Tree} {fs : List Found} :
      FitsAll ms ts fs → Fits (.group d ms) [.group d ts] (.group fs)
  | frag {x : String} {k : Kind} {ts : List Tree} :
      G.accepts k ts = true → Fits (.frag x k) ts (.frag x k ts)
  | rep {ms : List Matcher} {sep : Option Tok} {plus : Bool} {ts : List Tree}
      {rounds : List (List Found)} :
      Rounds ms sep ts rounds → (plus = true → rounds ≠ []) →
      Fits (.rep ms sep plus) ts (.rep rounds)

/-- The trees fit matchers one after another. -/
inductive FitsAll : List Matcher → List Tree → List Found → Prop
  | nil : FitsAll [] [] []
  | cons {m : Matcher} {ms : List Matcher} {a b : List Tree} {f : Found} {fs : List Found} :
      Fits m a f → FitsAll ms b fs → FitsAll (m :: ms) (a ++ b) (f :: fs)

/-- The trees fit a repetition's matchers round after round, with its separator between two
rounds. -/
inductive Rounds : List Matcher → Option Tok → List Tree → List (List Found) → Prop
  | nil {ms : List Matcher} {sep : Option Tok} : Rounds ms sep [] []
  | last {ms : List Matcher} {sep : Option Tok} {a : List Tree} {fs : List Found} :
      FitsAll ms a fs → Rounds ms sep a [fs]
  | cons {ms : List Matcher} {sep : Option Tok} {a b : List Tree} {fs gs : List Found}
      {rounds : List (List Found)} :
      FitsAll ms a fs → Rounds ms sep b (gs :: rounds) →
      Rounds ms sep (a ++ (sepTrees sep ++ b)) (fs :: gs :: rounds)

end

end

mutual

/-- Two matches that run each repetition the same number of times. -/
def Found.sameRounds : Found → Found → Bool
  | .tok, .tok => true
  | .group fs, .group gs => sameRoundsAll fs gs
  | .frag _ _ _, .frag _ _ _ => true
  | .rep rs, .rep rs' => sameRoundsEach rs rs'
  | _, _ => false

def sameRoundsAll : List Found → List Found → Bool
  | [], [] => true
  | f :: fs, g :: gs => f.sameRounds g && sameRoundsAll fs gs
  | _, _ => false

def sameRoundsEach : List (List Found) → List (List Found) → Bool
  | [], [] => true
  | r :: rs, r' :: rs' => sameRoundsAll r r' && sameRoundsEach rs rs'
  | _, _ => false

end

/-! ## What follows a matcher -/

section

variable {G : Grammar}

/-- What fits a token that ends a fragment begins with it. -/
theorem Fits.stops {m : Matcher} {a : List Tree} {f : Found} (h : Fits G m a f)
    (hm : m.isStop = true) (r : List Tree) : Stops (a ++ r) := by
  cases h with
  | tok => exact hm
  | _ => exact absurd hm (by simp [Matcher.isStop])

theorem Rounds.stops {m : Matcher} {ms : List Matcher} {sep : Option Tok} {a : List Tree}
    {fs : List Found} {rounds : List (List Found)} (h : Rounds G (m :: ms) sep a (fs :: rounds))
    (hm : m.isStop = true) (r : List Tree) : Stops (a ++ r) := by
  cases h with
  | last h =>
    cases h with
    | cons h _ => rw [List.append_assoc]; exact h.stops hm _
  | cons h _ =>
    cases h with
    | cons h _ => simp only [List.append_assoc]; exact h.stops hm _

/-- Where `follows` holds, what fits the matchers and comes after them ends an open fragment
that stands before them (macros.pattern-checks). -/
theorem FitsAll.stops : ∀ {ms : List Matcher} {b : List Tree} {fs : List Found} {after : Bool}
    {r : List Tree}, FitsAll G ms b fs → follows ms after = true → (after = true → Stops r) →
      Stops (b ++ r)
  | [], _, _, _, _, .nil, h, hr => hr h
  | .rep (m :: _) _ plus :: rest, _, _, after, r, .cons (a := a) (b := b) hm hms, h, hr => by
    simp only [follows, Bool.and_eq_true, Bool.or_eq_true] at h
    cases hm with
    | rep hrounds hplus =>
      rename_i rounds
      rw [List.append_assoc]
      cases rounds with
      | nil =>
        cases hrounds
        rcases h.2 with hp | hrest
        · exact absurd rfl (hplus hp)
        · rw [List.nil_append]; exact FitsAll.stops hms hrest hr
      | cons => exact hrounds.stops h.1 _
  | .rep [] _ _ :: _, _, _, _, _, .cons _ _, h, _ => by simp [follows, Matcher.isStop] at h
  | .tok _ :: _, _, _, _, _, .cons hm _, h, _ => by
    rw [List.append_assoc]; exact hm.stops (by simpa [follows] using h) _
  | .group _ _ :: _, _, _, _, _, .cons _ _, h, _ => by simp [follows, Matcher.isStop] at h
  | .frag _ _ :: _, _, _, _, _, .cons _ _, h, _ => by simp [follows, Matcher.isStop] at h

/-- What a repetition's rounds match ends an open fragment that stands before them, when the
rounds begin with a token that does, or hold nothing and are followed by one. -/
theorem Rounds.stops_all {ms : List Matcher} {b : List Tree} (hf : follows ms true = true)
    {r : List Tree} (hr : Stops r) :
    ∀ {rounds : List (List Found)}, Rounds G ms none b rounds → Stops (b ++ r) := by
  intro rounds
  induction rounds generalizing b with
  | nil => intro h; cases h; exact hr
  | cons fs rounds ih =>
    intro h
    cases h with
    | last h => exact h.stops hf fun _ => hr
    | cons h hrest => simp only [List.append_assoc]; exact h.stops hf fun _ => ih hrest

/-- What stands after a round that isn't the last ends an open fragment at the round's end: a
separator, or the next round (macros.pattern-checks). -/
theorem Rounds.after_stops {ms : List Matcher} {sep : Option Tok} {b r : List Tree}
    {rounds : List (List Found)} (h : Rounds G ms sep b rounds) (hsep : sep.all Tok.isStop = true)
    (hf : (sep.isSome || follows ms true) = true) (hr : Stops r) :
    Stops (sepTrees sep ++ b ++ r) := by
  cases sep with
  | some t => simpa [sepTrees, Stops] using hsep
  | none => exact h.stops_all (by simpa using hf) hr

/-! ## One way to fit -/

/-- What `split_unique` says of the ways to fit matchers in a round. -/
def Splits (G : Grammar) (ms : List Matcher) (after : Bool) : Prop :=
  ∀ {a b r r' : List Tree} {fs gs : List Found}, FitsAll G ms a fs → FitsAll G ms b gs →
    a ++ r = b ++ r' → (after = true → Stops r) → (after = true → Stops r') →
    sameRoundsAll fs gs = true → a = b ∧ fs = gs

theorem Rounds.unique {ms : List Matcher} {sep : Option Tok} {next : Bool}
    (hms : Splits G ms ((sep.isSome || follows ms true) && next)) (hsep : sep.all Tok.isStop = true) :
    ∀ {rs rs' : List (List Found)} {a b r r' : List Tree}, Rounds G ms sep a rs →
      Rounds G ms sep b rs' → a ++ r = b ++ r' → (next = true → Stops r) →
      (next = true → Stops r') → sameRoundsEach rs rs' = true → a = b ∧ rs = rs' := by
  intro rs
  induction rs with
  | nil =>
    intro rs' a b r r' ha hb h hr hr' hs
    cases rs' with
    | nil => cases ha; cases hb; exact ⟨rfl, rfl⟩
    | cons => simp [sameRoundsEach] at hs
  | cons fs rs ih =>
    intro rs' a b r r' ha hb h hr hr' hs
    cases rs' with
    | nil => simp [sameRoundsEach] at hs
    | cons gs rs' =>
      simp only [sameRoundsEach, Bool.and_eq_true] at hs
      cases ha with
      | last ha =>
        cases hb with
        | last hb =>
          obtain ⟨rfl, rfl⟩ := hms ha hb h (fun h => hr (Bool.and_eq_true _ _ ▸ h).2)
            (fun h => hr' (Bool.and_eq_true _ _ ▸ h).2) hs.1
          exact ⟨rfl, rfl⟩
        | cons => simp [sameRoundsEach] at hs
      | cons ha hrest =>
        cases hb with
        | last => simp [sameRoundsEach] at hs
        | cons hb hrest' =>
          simp only [List.append_assoc] at h
          obtain ⟨rfl, rfl⟩ := hms ha hb h
            (fun h => by
              rw [Bool.and_eq_true] at h
              rw [← List.append_assoc]
              exact hrest.after_stops hsep h.1 (hr h.2))
            (fun h => by
              rw [Bool.and_eq_true] at h
              rw [← List.append_assoc]
              exact hrest'.after_stops hsep h.1 (hr' h.2)) hs.1
          have h := List.append_cancel_left (List.append_cancel_left h)
          obtain ⟨rfl, hrs⟩ := ih hrest hrest' h hr hr' hs.2
          rw [hrs]
          exact ⟨rfl, rfl⟩

mutual

theorem Fits.unique : ∀ (m : Matcher) {next : Bool} {a b r r' : List Tree} {f g : Found},
    m.check next = true → Fits G m a f → Fits G m b g → a ++ r = b ++ r' →
    (next = true → Stops r) → (next = true → Stops r') → f.sameRounds g = true → a = b ∧ f = g
  | .tok _, _, _, _, _, _, _, _, _, .tok, .tok, _, _, _, _ => ⟨rfl, rfl⟩
  | .group _ ms, _, _, _, _, _, _, _, hc, .group ha, .group hb, h, _, _, hs => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Tree.group.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := FitsAll.unique ms hc ha hb (r := []) (r' := []) (by simp [h.1])
      (fun _ => trivial) (fun _ => trivial) hs
    exact ⟨rfl, rfl⟩
  | .frag _ k, _, _, _, _, _, _, _, hc, .frag ha, .frag hb, h, hr, hr', _ => by
    have hn : k.isOpen = true → _ := fun hk => by simpa [Matcher.check, hk] using hc
    obtain rfl := G.form_unique ha hb h (fun hk => hr (hn hk)) fun hk => hr' (hn hk)
    exact ⟨rfl, rfl⟩
  | .rep ms sep _, next, _, _, _, _, _, _, hc, .rep ha _, .rep hb _, h, hr, hr', hs => by
    simp only [Matcher.check, Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Rounds.unique (next := next)
      (fun ha hb h hr hr' hs => FitsAll.unique ms hc.2 ha hb h hr hr' hs) hc.1.2 ha hb h hr hr' hs
    exact ⟨rfl, rfl⟩

theorem FitsAll.unique : ∀ (ms : List Matcher) {after : Bool} {a b r r' : List Tree}
    {fs gs : List Found}, checkAll after ms = true → FitsAll G ms a fs → FitsAll G ms b gs →
    a ++ r = b ++ r' → (after = true → Stops r) → (after = true → Stops r') →
    sameRoundsAll fs gs = true → a = b ∧ fs = gs
  | [], _, _, _, _, _, _, _, _, .nil, .nil, _, _, _, _ => ⟨rfl, rfl⟩
  | m :: ms, _, _, _, _, _, _, _, hc, .cons ha has, .cons hb hbs, h, hr, hr', hs => by
    simp only [checkAll, Bool.and_eq_true] at hc
    simp only [sameRoundsAll, Bool.and_eq_true] at hs
    simp only [List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := Fits.unique m hc.1 ha hb h (fun hf => has.stops hf hr)
      (fun hf => hbs.stops hf hr') hs.1
    obtain ⟨rfl, rfl⟩ := FitsAll.unique ms hc.2 has hbs (List.append_cancel_left h) hr hr' hs.2
    exact ⟨rfl, rfl⟩

end

end

/-- **The rules on patterns leave one way to split a use.** Two ways of fitting the contents of a
use's group to a pattern that keeps the rules of macros.pattern-checks, which run each
repetition the same number of times, give each fragment the same form. So "the longest form of
its kind that its follower allows" (macros.matching) is the only one, and the only choice left
to matching is how many rounds a repetition runs, which macros.matching makes. -/
theorem split_unique (G : Grammar) {ms : List Matcher} (hc : checkAll true ms = true)
    {ts : List Tree} {fs gs : List Found} (hf : FitsAll G ms ts fs) (hg : FitsAll G ms ts gs)
    (hs : sameRoundsAll fs gs = true) : fs = gs :=
  (FitsAll.unique ms hc hf hg (r := []) (r' := []) rfl (fun _ => trivial) (fun _ => trivial) hs).2

end Stilt.Staging
