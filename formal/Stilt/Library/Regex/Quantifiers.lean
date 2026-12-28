import Stilt.Library.Regex.Search
import Stilt.Library.Regex.Choices

/-!
# The code of a quantifier does what the quantifier prefers

`does_rep`: where the code of a part leads to the matches of the part, that of its quantifier
leads to those of the quantifier, in order. A repetition that may match nothing holds a mark at
its start and one at its end, so that its end knows whether it started at the same position.
-/

namespace Stilt.Library.Regex

variable {P : List Op} {L : Nat} {points : List Nat}

variable (P L points) in
/-- Trying every way from the address and the position ends, and gives what `k` does. -/
def Leads (pc d : Nat) (k : Cont) (i : Nat) : Prop :=
  Halts P L points pc d i ∧ ∀ s, ways P L points pc d i s = k i s

section
variable {pc d e i : Nat} {k k' : Cont}

theorem Leads.congr (h : Leads P L points pc d k i) (hk : ∀ s, k i s = k' i s) :
    Leads P L points pc d k' i := ⟨h.1, fun s => (h.2 s).trans (hk s)⟩

theorem Leads.jump (hp : P[pc]? = some (.jump e)) (h : Leads P L points e d k i) :
    Leads P L points pc d k i := by
  obtain ⟨h1, h2⟩ := ways_jump hp h.1
  exact ⟨h1, fun s => (h2 s).trans (h.2 s)⟩

theorem Leads.enter (hp : P[pc]? = some .enter) (h : Leads P L points (pc + 1) (d + 1) k i) :
    Leads P L points pc d k i := by
  obtain ⟨h1, h2⟩ := ways_enter hp h.1
  exact ⟨h1, fun s => (h2 s).trans (h.2 s)⟩

theorem Leads.leave (hp : P[pc]? = some (.leave e)) (hd : d < L)
    (h : Leads P L points (if 0 < d then e else pc + 1) (d - 1) k i) : Leads P L points pc d k i := by
  obtain ⟨h1, h2⟩ := ways_leave hp hd h.1
  exact ⟨h1, fun s => (h2 s).trans (h.2 s)⟩

theorem Leads.choice {greedy : Bool} (hp : P[pc]? = some (Regex.choice (pc + 1) e greedy))
    (h : Leads P L points (pc + 1) d k i) (h' : Leads P L points e d k' i) :
    Leads P L points pc d (fun i s => if greedy then k i s ++ k' i s else k' i s ++ k i s) i := by
  cases greedy with
  | true =>
    obtain ⟨h1, h2⟩ := ways_split hp h.1 h'.1
    exact ⟨h1, fun s => by rw [h2, h.2, h'.2]; rfl⟩
  | false =>
    obtain ⟨h1, h2⟩ := ways_split hp h'.1 h.1
    exact ⟨h1, fun s => by rw [h2, h.2, h'.2]; rfl⟩

end

/-! ## The repetitions that have matched nothing yet -/

/-- Of `d` repetitions that started at `i`, those that have matched nothing at `j`. -/
def near (i d j : Nat) : Nat := if j = i then d else 0

theorem near_self (i d : Nat) : near i d i = d := ite_eq_left rfl

theorem near_lt {i j : Nat} (d : Nat) (h : i < j) : near i d j = 0 := ite_eq_right (by omega)

theorem near_le (i d j : Nat) : near i d j ≤ d := by unfold near; split <;> omega

theorem near_near {i j l : Nat} (d : Nat) (h : i ≤ j) (h' : j ≤ l) :
    near j (near i d j) l = near i d l := by
  unfold near; (repeat' split) <;> omega

theorem Next.le {null : Bool} {i j : Nat} (h : Next points null i j) : i ≤ j := by
  rcases h with h | h <;> omega

theorem Next.next {m n null : Bool} {i j l : Nat} (h : Next points m i j) (h' : Next points n j l)
    (hm : m = true → n = true → null = true) : Next points null i l :=
  (h.trans h').weak fun h => by rw [Bool.and_eq_true] at h; exact hm h.1 h.2

variable (P L points) in
/-- The code `c`, of `len` instructions, does what `f` does, wherever the program holds it and
`h` more repetitions fit in the marks. -/
def Does (c : Nat → List Op) (len : Nat) (f : Cont → Cont) (null : Bool) (h : Nat) : Prop :=
  ∀ b, Here P b (c b) → ∀ i d k, d + h < L →
    (∀ j, Next points null i j → Leads P L points (b + len) (near i d j) k j) →
      Leads P L points b d (f k) i

section
variable {c : Nat → List Op} {len h : Nat} {f : Cont → Cont} {null ends greedy : Bool}
  {k rest : Cont} {stop : Nat}

/-- One repetition goes on with `rest`, or when it matched nothing, with `k`. -/
theorem does_once (hc : Does P L points c len f null h) (hl : ∀ b, (c b).length = len) {b i d : Nat}
    (hb : Here P b (once ends c stop b)) (hd : d + (h + ends.toNat) < L)
    (h1 : ∀ j, i < j → j ≤ points.length → Leads P L points (b + width ends len) 0 rest j)
    (h2 : null = true → Leads P L points (if ends then stop else b + width ends len) d k i) :
    Leads P L points b d (oneMore f k rest) i := by
  cases ends with
  | false =>
    refine hc b hb i d (fun j s => if j = i then k j s else rest j s)
      (by simpa using hd) fun j hj => ?_
    rcases hj with ⟨h3, h4⟩ | ⟨rfl, hn⟩
    · rw [near_lt d h3]
      exact (h1 j h3 h4).congr fun s => by rw [ite_eq_right (by omega)]
    · rw [near_self]
      exact (h2 hn).congr fun s => by rw [ite_eq_left rfl]
  | true =>
    simp only [Bool.toNat_true] at hd
    obtain ⟨h3, h4⟩ := here_cons (show Here P b (.enter :: (c (b + 1) ++ [.leave stop])) from hb)
    obtain ⟨h4, h5⟩ := here_append h4
    rw [hl] at h5
    have h5 := (here_cons h5).1
    refine .enter h3 (hc (b + 1) h4 i (d + 1) (fun j s => if j = i then k j s else rest j s)
      (by omega) fun j hj => ?_)
    rcases hj with ⟨h6, h7⟩ | ⟨rfl, hn⟩
    · rw [near_lt _ h6]
      refine .leave h5 (by omega) ?_
      rw [ite_eq_right (by omega)]
      have h8 := h1 j h6 h7
      rw [show b + width true len = b + 1 + len + 1 by show b + (len + 2) = _; omega] at h8
      exact h8.congr fun s => by rw [ite_eq_right (by omega)]
    · rw [near_self]
      refine .leave h5 (by omega) ?_
      rw [ite_eq_left (by omega)]
      exact (h2 hn).congr fun s => by rw [ite_eq_left rfl]

theorem does_copies (hc : Does P L points c len f null h) (hl : ∀ b, (c b).length = len) :
    ∀ (n b i d : Nat), Here P b (copies ends c len stop b n) → d + (h + ends.toNat) < L →
      (∀ j, Next points (n == 0 || null) i j →
        Leads P L points (b + required len (width ends len) n) (near i d j) rest j) →
      (n ≠ 0 → null = true → ends = true → ∀ j, Next points true i j →
        Leads P L points stop (near i d j) k j) →
      (n ≠ 0 → null = true → ends = false → rest = k) →
        Leads P L points b d (atLeast f rest k n) i
  | 0, b, i, d, _, _, h1, _, _ => by
    have := h1 i (.inr ⟨rfl, rfl⟩)
    rwa [near_self] at this
  | 1, b, i, d, hb, hd, h1, h2, h3 => by
    refine does_once hc hl hb hd (fun j hj hj' => ?_) fun hn => ?_
    · have := h1 j (.inl ⟨hj, hj'⟩)
      rwa [near_lt d hj] at this
    · cases ends with
      | false =>
        have := h1 i (.inr ⟨rfl, hn⟩)
        rw [near_self, h3 (by omega) hn rfl] at this
        exact this
      | true =>
        have := h2 (by omega) hn rfl i (.inr ⟨rfl, rfl⟩)
        rwa [near_self] at this
  | n + 2, b, i, d, hb, hd, h1, h2, h3 => by
    obtain ⟨h4, h5⟩ := here_append (show Here P b (c b ++ copies ends c len stop (b + len) (n + 1)) from hb)
    rw [hl] at h5
    refine hc b h4 i d _ (by omega) fun j hj => ?_
    have hle := near_le i d j
    refine does_copies hc hl (n + 1) (b + len) j (near i d j) h5 (by omega) (fun l hl => ?_)
      (fun _ hn he l hl => ?_) fun _ => h3 (by omega)
    · rw [near_near d hj.le hl.le, Nat.add_assoc]
      exact h1 l (hj.next hl fun h _ => h)
    · rw [near_near d hj.le hl.le]
      exact h2 (by omega) hn he l (hj.next hl fun _ _ => rfl)

theorem does_forks (hc : Does P L points c len f null h) (hl : ∀ b, (c b).length = len) :
    ∀ (n b i d : Nat), Here P b (forks ends c len stop greedy b n) →
      b + n * (width ends len + 1) = stop → d + (h + ends.toNat) < L →
      (ends = false → null = true → n ≤ 1) →
      (∀ j, Next points true i j → Leads P L points stop (near i d j) k j) →
        Leads P L points b d (atMost f greedy k n) i := by
  intro n
  induction n with
  | zero =>
    intro b i d _ he _ _ h1
    rw [Nat.zero_mul] at he
    have := h1 i (.inr ⟨rfl, rfl⟩)
    rw [near_self, ← he] at this
    exact this
  | succ n ih =>
    intro b i d hb he hd hn h1
    obtain ⟨h2, h3⟩ := here_cons hb
    obtain ⟨h3, h4⟩ := here_append h3
    rw [length_once hl] at h4
    have he' : b + 1 + width ends len + n * (width ends len + 1) = stop := by
      rw [Nat.succ_mul] at he; omega
    have hs := h1 i (.inr ⟨rfl, rfl⟩)
    rw [near_self] at hs
    refine .choice h2 (does_once hc hl h3 hd (fun j hj hj' => ?_) fun hnull => ?_) hs
    · refine ih _ j 0 h4 he' (by omega) (fun h h' => by have := hn h h'; omega) fun l hl => ?_
      have := h1 l (Next.next (.inl ⟨hj, hj'⟩ : Next points true i j) hl fun _ _ => rfl)
      rwa [← near_near d (Nat.le_of_lt hj) hl.le, near_lt d hj] at this
    · cases ends with
      | true => exact hs
      | false =>
        have := hn rfl hnull
        obtain rfl : n = 0 := by omega
        rw [Nat.zero_mul] at he'
        rw [show b + 1 + width false len = stop by omega]
        exact hs

theorem does_cycle (hc : Does P L points c len f null h) (hl : ∀ b, (c b).length = len) {top : Nat}
    (hb : Here P top (cycle ends c stop greedy top)) (he : top + (width ends len + 2) = stop)
    (hn : ends = false → null = true → False) :
    ∀ n i d, d + (h + ends.toNat) < L → points.length - i < n →
      (∀ j, Next points true i j → Leads P L points stop (near i d j) k j) →
        Leads P L points top d (atMost f greedy k n) i := by
  obtain ⟨h2, h3⟩ := here_cons hb
  obtain ⟨h3, h4⟩ := here_append h3
  rw [length_once hl] at h4
  have h4 := (here_cons h4).1
  intro n
  induction n with
  | zero => intro i d _ h; omega
  | succ n ih =>
    intro i d hd hi h1
    have hs := h1 i (.inr ⟨rfl, rfl⟩)
    rw [near_self] at hs
    refine .choice h2 (does_once hc hl h3 hd (fun j hj hj' => .jump h4 ?_) fun hnull => ?_) hs
    · refine ih j 0 (by omega) (by omega) fun l hl => ?_
      have := h1 l (Next.next (.inl ⟨hj, hj'⟩ : Next points true i j) hl fun _ _ => rfl)
      rwa [← near_near d (Nat.le_of_lt hj) hl.le, near_lt d hj] at this
    · cases ends with
      | true => exact hs
      | false => exact (hn rfl hnull).elim

/-- The repetitions that a quantifier may have beyond its lower bound. -/
def beyond (points : List Nat) (min : Nat) : Option Nat → Nat
  | none => points.length + 1
  | some max => max - min

/-- A quantifier whose repetitions hold no marks takes a part that matches something, or has
nothing that would come after an empty repetition but its end. -/
theorem does_rep (hc : Does P L points c len f null h) (hl : ∀ b, (c b).length = len) {min : Nat}
    {max : Option Nat} (he : ends = false → null = true → max = some min ∨ max = some 1) :
    Does P L points (codeRep ends c len min max greedy) (countRep ends len min max)
      (fun k => atLeast f (atMost f greedy k (beyond points min max)) k min) (min == 0 || null)
      (h + ends.toNat) := by
  intro b hb i d k hd hk
  obtain ⟨h1, h2⟩ := here_append hb
  rw [length_copies hl] at h2
  have hall : null = true → ∀ j, Next points true i j →
      Leads P L points (b + countRep ends len min max) (near i d j) k j :=
    fun hn j hj => hk j (hj.weak fun _ => by rw [hn, Bool.or_true])
  refine does_copies hc hl min b i d h1 hd (fun j hj => ?_) (fun _ hn _ => hall hn)
    fun hm hn hf => ?_
  · have hle := near_le i d j
    have hs : ∀ l, Next points true j l → Leads P L points (b + countRep ends len min max)
        (near j (near i d j) l) k l := fun l hl => by
      rw [near_near d hj.le hl.le]
      exact hk l (hj.next hl fun h _ => h)
    cases max with
    | none =>
      exact does_cycle hc hl h2 (by unfold countRep; dsimp only; omega)
        (fun h h' => by rcases he h h' with h | h <;> cases h) _ j _ (by omega)
        (by show _ < points.length + 1; omega) hs
    | some max =>
      exact does_forks hc hl (max - min) _ j _ h2 (by unfold countRep; dsimp only; omega) (by omega)
        (fun h h' => by rcases he h h' with h | h <;> cases h <;> omega) hs
  · rcases he hf hn with rfl | rfl
    · show atMost f greedy k (min - min) = k
      rw [Nat.sub_self]; rfl
    · show atMost f greedy k (1 - min) = k
      rw [show 1 - min = 0 by omega]; rfl

end

end Stilt.Library.Regex
