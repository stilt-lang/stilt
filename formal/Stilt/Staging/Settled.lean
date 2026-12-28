import Stilt.Staging.Matching

/-!
# Patterns that match whatever fits them

Matching never goes back on a round it ran (macros.matching), so a repetition may take tokens
that what follows it needed. `settledAll` tells the patterns in which none can: what follows a
repetition begins with a token that isn't its separator, or is the end of its group when it has
no separator. Such a pattern, with the rules of macros.pattern-checks, matches every use that
fits it, with the one split there is (`runAll_complete`, `matches_iff_fits`).
-/

namespace Stilt.Staging

/-- The tokens that matchers and what follows them may begin with, `nexts` those of what
follows, when tokens alone tell. The end of a group may always come. -/
def comes : List Matcher → List Tok → Option (List Tok)
  | [], nexts => some nexts
  | .tok t :: _, _ => some [t]
  | .rep (.tok t :: _) _ plus :: rest, nexts =>
    if plus then some [t] else (comes rest nexts).map (t :: ·)
  | _ :: _, _ => none

/-- Whether matchers take one tree at least: one of them is no repetition. -/
def isSolid (ms : List Matcher) : Bool :=
  ms.any fun
    | .rep _ _ _ => false
    | _ => true

/-- Whether a repetition with a separator ends where `nexts` begins what follows it. -/
def endsBefore (sep : Option Tok) (nexts : List Tok) : Bool :=
  match sep with
  | some s => !nexts.contains s
  | none => nexts.isEmpty

/-- Whether no fragment of a kind can begin with the token. -/
def Kind.cannotBegin : Kind → Tok → Bool
  | .name, .lower _ | .Name, .upper _ => false
  | .name, _ | .Name, _ | .block, _ => true
  | _, t => t.isStop

/-- Whether no round can begin with one of the tokens. -/
def cannotBegin (nexts : List Tok) : List Matcher → Bool
  | .tok t :: _ => !nexts.contains t
  | .group _ _ :: _ => true
  | .frag _ k :: _ => nexts.all k.cannotBegin
  | _ => false

mutual

/-- Whether no round of a repetition of the matcher can take what follows it. -/
def Matcher.settled (nexts : Option (List Tok)) : Matcher → Bool
  | .tok _ | .frag _ _ => true
  | .group _ ms => settledAll (some []) ms
  | .rep ms sep _ =>
    nexts.any (fun ts => endsBefore sep ts && cannotBegin ts ms) && isSolid ms &&
      settledAll (nexts.bind fun ts => match sep with
        | some s => some (s :: ts)
        | none => (comes ms []).map (· ++ ts)) ms

def settledAll (nexts : Option (List Tok)) : List Matcher → Bool
  | [] => true
  | m :: ms => m.settled (nexts.bind (comes ms)) && settledAll nexts ms

end

/-- A list that is empty or begins with one of the tokens. -/
def Begins (nexts : List Tok) : List Tree → Prop
  | [] => True
  | .tok t :: _ => t ∈ nexts
  | .group _ _ :: _ => False

theorem Begins.mono {ns ns' : List Tok} (h : ∀ t ∈ ns, t ∈ ns') : ∀ {ts : List Tree},
    Begins ns ts → Begins ns' ts
  | [], _ => trivial
  | .tok _ :: _, hb => h _ hb
  | .group _ _ :: _, hb => hb

section

variable {G : Grammar}

theorem FitsAll.begins : ∀ {ms : List Matcher} {b r : List Tree} {fs : List Found}
    {nexts ns : List Tok}, FitsAll G ms b fs → comes ms nexts = some ns →
      isSolid ms = true ∨ Begins nexts r → Begins ns (b ++ r)
  | [], _, _, _, _, _, .nil, h, hr => by cases h; exact hr.resolve_left (by simp [isSolid])
  | .tok t :: _, _, _, _, _, _, .cons (.tok) _, h, _ => by cases h; simp [Begins]
  | .rep (.tok t :: ms) sep plus :: rest, _, r, _, nexts, ns, .cons (a := a) (b := b) (.rep (rounds := rs) hrs hp) hms, h, hr => by
    rw [List.append_assoc]
    cases rs with
    | cons fs rs =>
      have hb : ∀ c, Begins [t] (a ++ c) := fun c => by
        cases hrs with
        | last h => cases h with | cons h _ => cases h; simp [Begins]
        | cons h _ => cases h with | cons h _ => cases h; simp [Begins]
      refine (hb _).mono fun u hu => ?_
      simp only [List.mem_singleton] at hu
      subst hu
      simp only [comes] at h
      split at h
      · cases h; simp
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; simp
    | nil =>
      cases hrs
      simp only [comes] at h
      split at h
      · rename_i hplus; exact absurd rfl (hp hplus)
      · obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.1 h
        rw [List.nil_append]
        exact (FitsAll.begins hms h' (hr.imp_left (by simpa [isSolid] using ·))).mono fun u hu => List.mem_cons_of_mem _ hu
  | .rep [] _ _ :: _, _, _, _, _, _, .cons _ _, h, _ => by simp [comes] at h
  | .rep (.group _ _ :: _) _ _ :: _, _, _, _, _, _, .cons _ _, h, _ => by simp [comes] at h
  | .rep (.frag _ _ :: _) _ _ :: _, _, _, _, _, _, .cons _ _, h, _ => by simp [comes] at h
  | .rep (.rep _ _ _ :: _) _ _ :: _, _, _, _, _, _, .cons _ _, h, _ => by simp [comes] at h
  | .group _ _ :: _, _, _, _, _, _, .cons _ _, h, _ => by simp [comes] at h
  | .frag _ _ :: _, _, _, _, _, _, .cons _ _, h, _ => by simp [comes] at h

/-- What fits a solid list of matchers takes one tree or more. -/
theorem FitsAll.solid {ms : List Matcher} {a : List Tree} {fs : List Found} (h : FitsAll G ms a fs)
    (hs : isSolid ms = true) : a ≠ [] := by
  induction ms generalizing a fs with
  | nil => simp [isSolid] at hs
  | cons m ms ih =>
    cases h with
    | cons h hms =>
      rename_i a b f fs
      cases h with
      | tok | group _ => simp
      | frag h =>
        intro he
        rw [List.append_eq_nil_iff.1 he |>.1, G.accepts_nil] at h
        cases h
      | rep _ _ =>
        have := ih hms (by simpa [isSolid] using hs)
        simp [this]

/-- A token that no fragment of the kind can begin with doesn't begin a form. -/
theorem Grammar.not_begins {k : Kind} {t : Tok} {a : List Tree} (h : G.accepts k (.tok t :: a) = true)
    (hc : k.cannotBegin t = true) : False := by
  cases hk : k.isOpen with
  | true =>
    have hs := G.starts k hk t a (by rwa [G.accepts_open hk] at h)
    cases k <;> first
      | exact Bool.noConfusion hk
      | exact Bool.noConfusion (hs.symm.trans hc)
  | false =>
    have h1 := G.accepts_one hk h
    obtain rfl : a = [] := by simpa using h1
    cases k <;> cases t <;> first
      | exact Bool.noConfusion hk
      | exact Bool.noConfusion h
      | exact Bool.noConfusion hc

/-- A token that no round can begin with doesn't begin what fits a round. -/
theorem FitsAll.not_begins {ms : List Matcher} {a r : List Tree} {fs : List Found} {nexts : List Tok}
    (h : FitsAll G ms a fs) (hc : cannotBegin nexts ms = true) (ha : a ≠ []) :
    ¬ Begins nexts (a ++ r) := by
  intro hb
  cases h with
  | nil => exact ha rfl
  | @cons m ms a b f fs h _ =>
    cases h with
    | tok =>
      simp only [cannotBegin, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
      exact hc hb
    | group _ => exact hb
    | rep _ _ => simp [cannotBegin] at hc
    | @frag x k _ h =>
      cases a with
      | nil => rw [G.accepts_nil] at h; cases h
      | cons t a =>
        cases t with
        | group => exact hb
        | tok t => exact Grammar.not_begins h (List.all_eq_true.1 hc t hb)

/-- The tokens that may follow a round's matchers: the separator, or the next round's, or what
follows the repetition. -/
def roundNexts (ms : List Matcher) (sep : Option Tok) (nexts : List Tok) : Option (List Tok) :=
  match sep with
  | some s => some (s :: nexts)
  | none => (comes ms []).map (· ++ nexts)

/-- A repetition's rounds, matched one after another, are the ones that fit. -/
theorem rounds_complete {ms : List Matcher} {sep : Option Tok} {next : Bool} {nexts : List Tok}
    (hstep : ∀ {a r : List Tree} {fs : List Found}, FitsAll G ms a fs →
      (∀ inner, roundNexts ms sep nexts = some inner → Begins inner r) →
      (((sep.isSome || follows ms true) && next) = true → Stops r) →
      runAll G ms (a ++ r) = some (fs, r))
    (hsep : sep.all Tok.isStop = true) (hend : endsBefore sep nexts = true)
    (hbegin : cannotBegin nexts ms = true)
    (hsolid : isSolid ms = true) {r : List Tree} (hr : Begins nexts r) (hstop : next = true → Stops r) :
    ∀ {rs : List (List Found)} {a : List Tree}, Rounds G ms sep a rs → ∀ (n : Nat) (first : Bool),
      a.length + r.length ≤ n → (first = true ∨ rs ≠ []) →
      rounds (runAll G ms) sep n first ((if first then [] else sepTrees sep) ++ (a ++ r)) = (rs, r) := by
  -- A round matches nothing at what follows the repetition.
  have hnone : ∀ fs rest, runAll G ms r = some (fs, rest) → False := fun fs rest h => by
    obtain ⟨a, rfl, ha⟩ := runAll_fits ms h
    exact ha.not_begins hbegin (ha.solid hsolid) hr
  have hlast : ∀ n first, roundStart sep first r = none ∨ roundStart sep first r = some r →
      rounds (runAll G ms) sep n first r = ([], r) := fun n first hs => by
    cases n with
    | zero => rfl
    | succ n =>
      unfold rounds
      rcases hs with hs | hs <;> rw [hs]
      dsimp only
      cases h : runAll G ms r with
      | none => rfl
      | some p => exact (hnone p.1 p.2 h).elim
  have hstart : ∀ (first : Bool) (ts : List Tree),
      roundStart sep first ((if first then [] else sepTrees sep) ++ ts) = some ts := fun first ts => by
    cases first <;> cases sep <;> simp [roundStart, sepTrees]
  have hstart' : roundStart sep false r = none ∨ roundStart sep false r = some r := by
    cases sep with
    | none => exact .inr rfl
    | some s =>
      left
      cases r with
      | nil => rfl
      | cons t r =>
        cases t with
        | group => rfl
        | tok t =>
          simp only [endsBefore, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hend
          have hne : t ≠ s := fun h => hend (h ▸ hr)
          simp [roundStart, hne]
  -- What follows the repetition may follow a round.
  have hinner_r : ∀ inner, roundNexts ms sep nexts = some inner → Begins inner r :=
      fun inner hinner => hr.mono fun t ht => by
    unfold roundNexts at hinner
    split at hinner
    · cases hinner; exact List.mem_cons_of_mem _ ht
    · obtain ⟨ns, _, rfl⟩ := Option.map_eq_some_iff.1 hinner
      exact List.mem_append_right _ ht
  intro rs
  induction rs with
  | nil =>
    intro a h n first hn hf
    cases h
    obtain rfl : first = true := by simpa using hf
    exact hlast n true (.inr rfl)
  | cons fs rs ih =>
    intro a h n first hn _
    -- The first round, with what follows it.
    have hround : ∀ {b rest : List Tree}, FitsAll G ms b fs →
        (∀ inner, roundNexts ms sep nexts = some inner → Begins inner rest) →
        (((sep.isSome || follows ms true) && next) = true → Stops rest) → b.length + rest.length ≤ n →
        ∃ m, rest.length ≤ m ∧ n = m + 1 ∧
          rounds (runAll G ms) sep n first ((if first then [] else sepTrees sep) ++ (b ++ rest)) =
            (fs :: (rounds (runAll G ms) sep m false rest).1, (rounds (runAll G ms) sep m false rest).2) := by
      intro b rest hb hrest hs hlen
      have hpos : 0 < b.length := List.length_pos_iff.2 (hb.solid hsolid)
      cases n with
      | zero => omega
      | succ m =>
        refine ⟨m, by omega, rfl, ?_⟩
        conv => lhs; unfold rounds
        rw [hstart]
        dsimp only
        rw [hstep hb hrest hs]
        simp [hpos]
    cases h with
    | last h =>
      obtain ⟨m, _, rfl, he⟩ := hround h hinner_r (fun h => hstop (by simp_all)) hn
      rw [he, hlast m false hstart']
    | @cons _ _ a b _ gs rs h hrest =>
      simp only [List.append_assoc, List.length_append] at hn ⊢
      have hbegins : ∀ inner, roundNexts ms sep nexts = some inner →
          Begins inner (sepTrees sep ++ (b ++ r)) := fun inner hinner => by
        unfold roundNexts at hinner
        split at hinner
        · cases hinner; simp [sepTrees, Begins]
        · obtain ⟨ns, hc, rfl⟩ := Option.map_eq_some_iff.1 hinner
          have : Begins ns (b ++ r) := by
            cases hrest with
            | last h => exact h.begins hc (.inl hsolid)
            | cons h _ => rw [List.append_assoc]; exact h.begins hc (.inl hsolid)
          exact this.mono fun t ht => List.mem_append_left _ ht
      obtain ⟨m, hm, rfl, he⟩ := hround h hbegins (fun h => by
          rw [Bool.and_eq_true] at h
          rw [← List.append_assoc]
          exact hrest.after_stops hsep h.1 (hstop h.2)) (by simp; omega)
      have := ih hrest m false (by simp at hm; omega) (.inr (by simp))
      simp only [Bool.false_eq_true, ite_false] at this
      rw [he, this]

mutual

theorem Matcher.run_complete : ∀ (m : Matcher) {next : Bool} {nexts : Option (List Tok)}
    {a r : List Tree} {f : Found}, m.check next = true → m.settled nexts = true → Fits G m a f →
    (∀ ns, nexts = some ns → Begins ns r) → (next = true → Stops r) → m.run G (a ++ r) = some (f, r)
  | .tok _, _, _, _, _, _, _, _, .tok, _, _ => by simp [Matcher.run]
  | .group _ ms, _, _, _, _, _, hc, hs, .group h, _, _ => by
    have := runAll_complete ms (r := []) hc hs h (fun _ h => by cases h; trivial) fun _ => trivial
    rw [List.append_nil] at this
    simp [Matcher.run, this]
  | .frag x k, next, _, a, r, _, hc, _, .frag h, _, hstop => by
    have : k.isOpen = true → Stops r := fun hk => hstop (by simpa [Matcher.check, hk] using hc)
    simp [Matcher.run, Grammar.longest_eq h this]
  | .rep ms sep plus, next, nexts, a, r, _, hc, hs, .rep hrs hp, hb, hstop => by
    simp only [Matcher.check, Bool.and_eq_true] at hc
    simp only [Matcher.settled, Bool.and_eq_true] at hs
    cases nexts with
    | none => simp at hs
    | some ns =>
      simp only [Option.any_some, Bool.and_eq_true, Option.bind_some] at hs
      rename_i rs
      have hrun := rounds_complete (nexts := ns)
        (fun h hb hs' => runAll_complete ms hc.2 hs.2 h hb hs') hc.1.2 hs.1.1.1 hs.1.1.2 hs.1.2
        (hb ns rfl) hstop hrs (a ++ r).length true (by simp) (.inl rfl)
      simp only [ite_true, List.nil_append] at hrun
      simp only [Matcher.run, hrun]
      cases plus <;> cases rs <;> simp_all

theorem runAll_complete : ∀ (ms : List Matcher) {after : Bool} {nexts : Option (List Tok)}
    {a r : List Tree} {fs : List Found}, checkAll after ms = true → settledAll nexts ms = true →
    FitsAll G ms a fs → (∀ ns, nexts = some ns → Begins ns r) → (after = true → Stops r) →
    runAll G ms (a ++ r) = some (fs, r)
  | [], _, _, _, _, _, _, _, .nil, _, _ => rfl
  | m :: ms, after, nexts, _, r, _, hc, hs, .cons (a := a) (b := b) h hms, hb, hstop => by
    simp only [checkAll, Bool.and_eq_true] at hc
    simp only [settledAll, Bool.and_eq_true] at hs
    have h₁ := Matcher.run_complete m (r := b ++ r) hc.1 hs.1 h (fun ns h => by
      obtain ⟨ns', rfl, h⟩ := Option.bind_eq_some_iff.1 h
      exact hms.begins h (.inr (hb _ rfl))) fun hf => hms.stops hf hstop
    have h₂ := runAll_complete ms hc.2 hs.2 hms hb hstop
    simp [runAll, List.append_assoc, h₁, h₂]

end

/-- **Matching finds the one split there is.** A pattern that keeps the rules of
macros.pattern-checks and leaves no choice on its rounds matches the contents of a use's group
exactly when they fit it, and what matching finds is the only way they do: taking the longest
form and the most rounds (macros.matching) loses no use. -/
theorem matches_iff_fits {ms : List Matcher} (hc : checkAll true ms = true)
    (hs : settledAll (some []) ms = true) {ts : List Tree} {fs : List Found} :
    runAll G ms ts = some (fs, []) ↔ FitsAll G ms ts fs := by
  constructor
  · intro h
    obtain ⟨a, rfl, ha⟩ := runAll_fits ms h
    rwa [List.append_nil]
  · intro h
    have := runAll_complete ms (r := []) hc hs h (fun _ h => by cases h; trivial) fun _ => trivial
    rwa [List.append_nil] at this

end

end Stilt.Staging
