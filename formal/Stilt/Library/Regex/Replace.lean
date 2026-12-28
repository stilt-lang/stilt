import Stilt.Library.Regex.Find

/-!
# What `$` stands for in a replacement

`expand` of `std.regex`, on scalar values. `expand_template` says that it gives what
std.regex-replacing says a replacement stands for, where a number is all the digits that follow
its `$`. The source caps a number while it reads it, which changes nothing: the cap is over the
number of groups that a pattern can have.
-/

namespace Stilt.Library.Regex

/-- `is_ascii_digit()`. -/
def isDigit (c : Nat) : Bool := decide (48 ≤ c) && decide (c ≤ 57)

/-- `(g.min(100000) * 10).saturating_add(d)`, or `d` when there is no digit before. -/
def step (g : Option Nat) (c : Nat) : Option Nat :=
  match g with
  | none => some (c - 48)
  | some g => some (min g 100000 * 10 + (c - 48))

/-- The loop that reads the digits after a `$`: their number, and what follows them. -/
def number : Option Nat → List Nat → Option Nat × List Nat
  | g, [] => (g, [])
  | g, c :: cs => if isDigit c then number (step g c) cs else (g, c :: cs)

/-- The loop of `expand`, where `text` gives the text of each group, `[]` for one that took no
part in the match. -/
def expandTurns (text : Nat → List Nat) (groups : Nat) : Nat → List Nat → List Nat
  | 0, _ | _ + 1, [] => []
  | n + 1, c :: cs =>
    if c ≠ 36 then c :: expandTurns text groups n cs
    else if cs.head? = some 36 then 36 :: expandTurns text groups n cs.tail
    else match number none cs with
      | (none, cs) => 36 :: expandTurns text groups n cs
      | (some g, cs) => (if g ≤ groups then text g else []) ++ expandTurns text groups n cs

/-- `expand(to, chars, at, slots, groups)`. -/
def expand (text : Nat → List Nat) (groups : Nat) (to : List Nat) : List Nat :=
  expandTurns text groups to.length to

/-- The number that digits write in decimal. -/
def decimal (ds : List Nat) : Nat := ds.foldl (fun n c => n * 10 + (c - 48)) 0

/-- What a replacement stands for, as std.regex-replacing says it. -/
inductive Template (text : Nat → List Nat) (groups : Nat) : List Nat → List Nat → Prop
  | nil : Template text groups [] []
  | char {c t r} : c ≠ 36 → Template text groups t r → Template text groups (c :: t) (c :: r)
  | dollar {t r} : Template text groups t r → Template text groups (36 :: 36 :: t) (36 :: r)
  | group {ds t r} : ds ≠ [] → (∀ d ∈ ds, isDigit d = true) → (∀ c, t.head? = some c → isDigit c = false) →
      decimal ds ≤ groups → Template text groups t r →
      Template text groups (36 :: (ds ++ t)) (text (decimal ds) ++ r)
  | absent {ds t r} : ds ≠ [] → (∀ d ∈ ds, isDigit d = true) → (∀ c, t.head? = some c → isDigit c = false) →
      groups < decimal ds → Template text groups t r → Template text groups (36 :: (ds ++ t)) r
  | alone {t r} : (∀ c, t.head? = some c → isDigit c = false ∧ c ≠ 36) → Template text groups t r →
      Template text groups (36 :: t) (36 :: r)

/-- A number that the cap changes is over 1,000,000 both before and after. -/
def Near (g n : Nat) : Prop := g = n ∨ 1000000 ≤ g ∧ 1000000 ≤ n

theorem near_step {g n : Nat} (c : Nat) (h : Near g n) :
    Near (min g 100000 * 10 + (c - 48)) (n * 10 + (c - 48)) := by
  unfold Near at h ⊢; omega

theorem number_some (cs : List Nat) (g n : Nat) (h : Near g n) :
    ∃ ds t g', cs = ds ++ t ∧ (∀ d ∈ ds, isDigit d = true) ∧
      (∀ c, t.head? = some c → isDigit c = false) ∧ number (some g) cs = (some g', t) ∧
      Near g' (ds.foldl (fun n c => n * 10 + (c - 48)) n) := by
  induction cs generalizing g n with
  | nil => exact ⟨[], [], g, rfl, fun _ h => by (cases h), fun _ h => by (cases h), rfl, h⟩
  | cons c cs ih =>
    unfold number
    by_cases hc : isDigit c = true
    · rw [ite_eq_left hc]
      obtain ⟨ds, t, g', rfl, h1, h2, h3, h4⟩ := ih _ _ (near_step c h)
      exact ⟨c :: ds, t, g', rfl, fun d hd => (List.mem_cons.1 hd).elim (fun h => h ▸ hc) (h1 d), h2, h3, h4⟩
    · rw [ite_eq_right hc]
      exact ⟨[], c :: cs, g, rfl, fun _ h => by (cases h), fun d hd => by cases hd; simpa using hc, rfl, h⟩

theorem number_none (cs : List Nat) : (∃ ds t g, cs = ds ++ t ∧ ds ≠ [] ∧
      (∀ d ∈ ds, isDigit d = true) ∧ (∀ c, t.head? = some c → isDigit c = false) ∧
      number none cs = (some g, t) ∧ Near g (decimal ds)) ∨
    (∀ c, cs.head? = some c → isDigit c = false) ∧ number none cs = (none, cs) := by
  cases cs with
  | nil => exact .inr ⟨fun _ h => by (cases h), rfl⟩
  | cons c cs =>
    unfold number
    by_cases hc : isDigit c = true
    · rw [ite_eq_left hc]
      obtain ⟨ds, t, g, rfl, h1, h2, h3, h4⟩ := number_some cs (c - 48) (0 * 10 + (c - 48)) (.inl (by omega))
      exact .inl ⟨c :: ds, t, g, rfl, by simp,
        fun d hd => (List.mem_cons.1 hd).elim (fun h => h ▸ hc) (h1 d), h2, h3, h4⟩
    · rw [ite_eq_right hc]
      exact .inr ⟨fun d hd => by cases hd; simpa using hc, rfl⟩

/-- `expand` gives what the replacement stands for: `$n` the text of group `n`, or nothing when
the pattern has no such group or it took no part, `$$` a `$`, and any other `$` itself
(std.regex-replacing). A pattern has fewer than 1,000,000 groups, since its size counts them. -/
theorem expand_template {text : Nat → List Nat} {groups : Nat} (hg : groups < 1000000)
    (to : List Nat) : Template text groups to (expand text groups to) := by
  suffices h : ∀ n to, to.length ≤ n → Template text groups to (expandTurns text groups n to) from
    h _ to (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro to h; rw [List.length_eq_zero_iff.1 (by omega : to.length = 0)]; exact .nil
  | succ n ih =>
    intro to h
    cases to with
    | nil => exact .nil
    | cons c cs =>
      rw [List.length_cons] at h
      unfold expandTurns
      by_cases hc : c ≠ 36
      · rw [ite_eq_left hc]; exact .char hc (ih cs (by omega))
      rw [ite_eq_right hc]
      obtain rfl : c = 36 := Decidable.not_not.1 hc
      by_cases hd : cs.head? = some 36
      · rw [ite_eq_left hd]
        cases cs with
        | nil => cases hd
        | cons d cs => cases hd; rw [List.length_cons] at h; exact .dollar (ih cs (by omega))
      rw [ite_eq_right hd]
      rcases number_none cs with ⟨ds, t, g, rfl, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
      · rw [h4]
        dsimp only
        have ht := ih t (by rw [List.length_append] at h; omega)
        unfold Near at h5
        by_cases hle : g ≤ groups
        · rw [ite_eq_left hle]
          obtain rfl : g = decimal ds := by omega
          exact .group h1 h2 h3 hle ht
        · rw [ite_eq_right hle]
          exact .absent h1 h2 h3 (by omega) ht
      · rw [h2]
        exact .alone (fun c hc => ⟨h1 c hc, fun he => hd (he ▸ hc)⟩) (ih cs (by omega))

/-- The digits before a text that doesn't start with one are determined. -/
theorem digits_unique {ds ds' t t' : List Nat} (h : ds ++ t = ds' ++ t')
    (h1 : ∀ d ∈ ds, isDigit d = true) (h1' : ∀ d ∈ ds', isDigit d = true)
    (h2 : ∀ c, t.head? = some c → isDigit c = false)
    (h2' : ∀ c, t'.head? = some c → isDigit c = false) : ds = ds' ∧ t = t' := by
  induction ds generalizing ds' with
  | nil =>
    cases ds' with
    | nil => exact ⟨rfl, h⟩
    | cons d ds' =>
      have := h2 d (by rw [List.nil_append] at h; rw [h]; rfl)
      rw [h1' d List.mem_cons_self] at this; cases this
  | cons d ds ih =>
    cases ds' with
    | nil =>
      have := h2' d (by rw [List.nil_append] at h; rw [← h]; rfl)
      rw [h1 d List.mem_cons_self] at this; cases this
    | cons d' ds' =>
      rw [List.cons_append, List.cons_append] at h
      obtain ⟨rfl, h5⟩ := List.cons.inj h
      obtain ⟨rfl, rfl⟩ := ih h5 (fun d hd => h1 d (List.mem_cons_of_mem _ hd))
        fun d hd => h1' d (List.mem_cons_of_mem _ hd)
      exact ⟨rfl, rfl⟩

/-- A replacement stands for only one text. -/
theorem Template.unique {text : Nat → List Nat} {groups : Nat} {to r r' : List Nat}
    (h : Template text groups to r) (h' : Template text groups to r') : r = r' := by
  have digit36 : isDigit 36 = false := rfl
  have first : ∀ {ds t : List Nat}, ds ≠ [] → (∀ d ∈ ds, isDigit d = true) →
      ∃ d, (ds ++ t).head? = some d ∧ isDigit d = true := fun {ds t} h1 h2 => by
    cases ds with
    | nil => exact absurd rfl h1
    | cons d ds => exact ⟨d, rfl, h2 d List.mem_cons_self⟩
  induction h generalizing r' with
  | nil => cases h'; rfl
  | char hc _ ih =>
    cases h' with
    | char _ h' => rw [ih h']
    | dollar | group | absent | alone => exact absurd rfl hc
  | @dollar t r _ ih =>
    generalize ht : 36 :: t = u at h'
    cases h' with
    | char hc => exact absurd rfl hc
    | dollar h' => cases ht; rw [ih h']
    | group h1 h2 =>
      obtain ⟨d, h3, h4⟩ := first h1 h2 (t := _)
      rw [← ht] at h3; cases h3; rw [digit36] at h4; cases h4
    | absent h1 h2 =>
      obtain ⟨d, h3, h4⟩ := first h1 h2 (t := _)
      rw [← ht] at h3; cases h3; rw [digit36] at h4; cases h4
    | alone h1 => exact absurd rfl (h1 36 (by rw [← ht]; rfl)).2
  | @group ds t r h1 h2 h3 h4 _ ih =>
    generalize ht : ds ++ t = u at h'
    cases h' with
    | char hc => exact absurd rfl hc
    | dollar h' =>
      obtain ⟨d, h5, h6⟩ := first h1 h2 (t := t)
      rw [ht] at h5; cases h5; rw [digit36] at h6; cases h6
    | group h1' h2' h3' h4' h' =>
      obtain ⟨rfl, rfl⟩ := digits_unique ht h2 h2' h3 h3'; rw [ih h']
    | absent h1' h2' h3' h4' h' =>
      obtain ⟨rfl, rfl⟩ := digits_unique ht h2 h2' h3 h3'; omega
    | alone h5 =>
      obtain ⟨d, h6, h7⟩ := first h1 h2 (t := t)
      rw [(h5 d (ht ▸ h6)).1] at h7; cases h7
  | @absent ds t r h1 h2 h3 h4 _ ih =>
    generalize ht : ds ++ t = u at h'
    cases h' with
    | char hc => exact absurd rfl hc
    | dollar h' =>
      obtain ⟨d, h5, h6⟩ := first h1 h2 (t := t)
      rw [ht] at h5; cases h5; rw [digit36] at h6; cases h6
    | group h1' h2' h3' h4' h' =>
      obtain ⟨rfl, rfl⟩ := digits_unique ht h2 h2' h3 h3'; omega
    | absent h1' h2' h3' h4' h' =>
      obtain ⟨rfl, rfl⟩ := digits_unique ht h2 h2' h3 h3'; exact ih h'
    | alone h5 =>
      obtain ⟨d, h6, h7⟩ := first h1 h2 (t := t)
      rw [(h5 d (ht ▸ h6)).1] at h7; cases h7
  | @alone t r h1 _ ih =>
    generalize ht : t = u at h'
    cases h' with
    | char hc => exact absurd rfl hc
    | dollar h' => exact absurd rfl (h1 36 (by rw [ht]; rfl)).2
    | group h2 h3 =>
      obtain ⟨d, h4, h5⟩ := first h2 h3 (t := _)
      rw [(h1 d (ht ▸ h4)).1] at h5; cases h5
    | absent h2 h3 =>
      obtain ⟨d, h4, h5⟩ := first h2 h3 (t := _)
      rw [(h1 d (ht ▸ h4)).1] at h5; cases h5
    | alone _ h' => subst ht; rw [ih h']

/-! ## Examples

`$2.$1` with the groups `a` and `b`, `$$1`, a `$` at the end, and a group that the pattern
doesn't have. -/

def groupText : Nat → List Nat
  | 1 => [97]
  | 2 => [98]
  | _ => []

#guard expand groupText 2 [36, 50, 46, 36, 49] = [98, 46, 97]
#guard expand groupText 2 [36, 36, 49] = [36, 49]
#guard expand groupText 2 [97, 36] = [97, 36]
#guard expand groupText 2 [36, 49, 48, 33] = [33]

end Stilt.Library.Regex
