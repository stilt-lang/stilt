/-!
# Causes first

Diagnostics are listed with a cause before what it may have caused (errors.order). The declarations
that have some are numbered by file path and position, and `names i` holds those that `i` names.
`visit` takes them in that order, each after those it names.

A declaration that names another comes after it (`causes_before`), unless they name each other in a
cycle, however long. There the first one visited comes last (`cycle_last`). No declaration is lost
or listed twice (`causesFirst_perm`), and those that name none that comes after them stay in their
order (`causesFirst_plain`).
-/

namespace Stilt.Grammar.Reports

/-- Where a visit is: the declarations met, the last one first, and those listed. -/
structure Visit where
  met : List Nat := []
  listed : List Nat := []

/-- Visits the declarations `is`. One that isn't met yet is listed after those it names. `fuel` is
at least how many aren't met. -/
def visit (names : Nat → List Nat) : (fuel : Nat) → (is : List Nat) → Visit → Visit
  | _, [], s => s
  | 0, _ :: _, s => s
  | f + 1, i :: is, s =>
    if i ∈ s.met then visit names (f + 1) is s
    else
      let r := visit names f (names i) { s with met := i :: s.met }
      visit names (f + 1) is { r with listed := r.listed ++ [i] }
termination_by f is => (f, is.length)

/-- The visit of `n` declarations. -/
def visits (names : Nat → List Nat) (n : Nat) : Visit := visit names n (List.range n) {}

/-- The declarations, each after those it names. -/
def causesFirst (names : Nat → List Nat) (n : Nat) : List Nat := (visits names n).listed

variable {names : Nat → List Nat}

/-- `Reaches names i j`: `i` names `j`, or one that names it, and so on. -/
inductive Reaches (names : Nat → List Nat) : Nat → Nat → Prop
  | refl (i : Nat) : Reaches names i i
  | step {i j k : Nat} : j ∈ names i → Reaches names j k → Reaches names i k

theorem Reaches.trans {i j k : Nat} (h : Reaches names i j) (h' : Reaches names j k) :
    Reaches names i k := by
  induction h with
  | refl => exact h'
  | step hj _ ih => exact .step hj (ih h')

/-- Two declarations in one cycle: each names the other, through others or not. -/
def Cyclic (names : Nat → List Nat) (i j : Nat) : Prop := Reaches names i j ∧ Reaches names j i

/-- `c` is listed before `i`. -/
def Before (c i : Nat) (l : List Nat) : Prop := ∃ a b, l = a ++ i :: b ∧ c ∈ a

theorem Before.append_left {c i : Nat} {l : List Nat} (h : Before c i l) (m : List Nat) :
    Before c i (m ++ l) := by
  obtain ⟨a, b, rfl, hc⟩ := h
  exact ⟨m ++ a, b, by simp, List.mem_append_right _ hc⟩

theorem Before.append_right {c i : Nat} {l : List Nat} (h : Before c i l) (m : List Nat) :
    Before c i (l ++ m) := by
  obtain ⟨a, b, rfl, hc⟩ := h
  exact ⟨a, b ++ m, by simp, hc⟩

/-- Each declaration of a list names only some that are listed before it, or that reach it. -/
def Caused (names : Nat → List Nat) : (before : List Nat) → List Nat → Prop
  | _, [] => True
  | before, i :: is =>
    (∀ j ∈ names i, j ∈ before ∨ Reaches names j i) ∧ Caused names (before ++ [i]) is

theorem caused_append : ∀ {l before m : List Nat},
    Caused names before (l ++ m) ↔ Caused names before l ∧ Caused names (before ++ l) m
  | [], _, _ => by simp [Caused]
  | i :: l, before, m => by simp [Caused, caused_append (l := l), and_assoc]

theorem Caused.split {before a b : List Nat} {i : Nat} (h : Caused names before (a ++ i :: b)) :
    ∀ j ∈ names i, j ∈ before ++ a ∨ Reaches names j i := (caused_append.1 h).2.1

theorem split_append {a b u w : List Nat} {k : Nat} (h : a ++ b = u ++ k :: w) :
    (∃ w', a = u ++ k :: w' ∧ w = w' ++ b) ∨ ∃ u', b = u' ++ k :: w ∧ u = a ++ u' := by
  rcases List.append_eq_append_iff.1 h with ⟨u', hu, hb⟩ | ⟨w', ha, hw⟩
  · exact .inr ⟨u', hb, hu⟩
  · match w', ha, hw with
    | [], ha, hw => exact .inr ⟨[], by simpa using hw.symm, by simpa using ha.symm⟩
    | c :: w', ha, hw =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      exact .inl ⟨w', ha, rfl⟩

/-- How many of the `n` declarations aren't met. -/
def unmet (n : Nat) (met : List Nat) : Nat := ((List.range n).filter (· ∉ met)).length

theorem unmet_mono {n : Nat} {m m' : List Nat} (h : ∀ i ∈ m, i ∈ m') : unmet n m' ≤ unmet n m := by
  refine List.Sublist.length_le ?_
  have : (List.range n).filter (· ∉ m') = ((List.range n).filter (· ∉ m)).filter (· ∉ m') := by
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    by_cases hi : i ∈ m <;> simp [hi, h i]
  exact this ▸ List.filter_sublist

theorem unmet_cons {n i : Nat} {m : List Nat} (hi : i < n) (hm : i ∉ m) :
    unmet n (i :: m) < unmet n m := by
  have : (List.range n).filter (· ∉ i :: m) = ((List.range n).filter (· ∉ m)).filter (· ≠ i) := by
    rw [List.filter_filter]
    refine List.filter_congr fun j _ => ?_
    by_cases h : j = i <;> simp [h]
  rw [unmet, this]
  exact List.length_filter_lt_length_iff_exists.2
    ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simpa using hm⟩, by simp⟩

/-- What a visit of `is` does from `s`: it meets `vs`, the last one first, and lists them as `new`.
-/
structure Visited (names : Nat → List Nat) (is : List Nat) (s r : Visit) (vs new : List Nat) :
    Prop where
  met : r.met = vs ++ s.met
  listed : r.listed = s.listed ++ new
  same : ∀ i, i ∈ new ↔ i ∈ vs
  fresh : ∀ i ∈ vs, i ∉ s.met
  nodup : new.Nodup
  all : ∀ i ∈ is, i ∈ r.met
  closed : ∀ i ∈ vs, ∀ j ∈ names i, j ∈ r.met
  caused : Caused names s.listed new
  cycle : ∀ u i w, vs = u ++ i :: w → (∀ c ∈ w ++ s.met, ¬Cyclic names i c) →
    ∀ c, Cyclic names i c → c ≠ i → Before c i new

theorem Visited.nil {s : Visit} : Visited names [] s s [] [] where
  met := rfl
  listed := by simp
  same := by simp
  fresh := by simp
  nodup := List.nodup_nil
  all := by simp
  closed := by simp
  caused := trivial
  cycle := by simp

/-- Everything in the cycle of `i` is met from it, when none of the cycle was met before. -/
theorem met_cycle {i : Nat} {s r : Visit} {vs new : List Nat}
    (h : Visited names (names i) { s with met := i :: s.met } r vs new)
    (hs : ∀ c ∈ s.met, ¬Cyclic names i c) {x c : Nat} (hp : Reaches names x c)
    (hx : x = i ∨ x ∈ vs) (hi : Reaches names i x) (hc : Reaches names c i) : c = i ∨ c ∈ vs := by
  induction hp with
  | refl => exact hx
  | @step x j c hj hp ih =>
    have hm : j ∈ r.met := by
      rcases hx with rfl | hx
      · exact h.all j hj
      · exact h.closed x hx j hj
    have hr := hi.trans (.step hj (.refl j))
    refine ih ?_ hr hc
    rw [h.met] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact .inr hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact .inl rfl
      · exact absurd ⟨hr, hp.trans hc⟩ (hs j hm)

/-- One more declaration, `i`, then the others. -/
theorem Visited.cons {i : Nat} {is : List Nat} {s r q : Visit} {vs new us more : List Nat}
    (hi : i ∉ s.met)
    (ho : ∀ o ∈ s.met, o ∉ s.listed → Reaches names o i)
    (h : Visited names (names i) { s with met := i :: s.met } r vs new)
    (h' : Visited names is { r with listed := r.listed ++ [i] } q us more) :
    Visited names (i :: is) s q (us ++ (vs ++ [i])) (new ++ i :: more) where
  met := by simp [h'.met, h.met]
  listed := by simp [h'.listed, h.listed]
  same j := by simp [h.same, h'.same]; grind
  fresh j hj := by
    have h1 := h.fresh j
    have h2 := h'.fresh j
    simp only [h.met, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj h1 h2
    grind
  nodup := by
    have h1 := fun j => h.fresh j
    have h2 := fun j => h'.fresh j
    have e1 := h.same
    have e2 := h'.same
    have n1 := h.nodup
    have n2 := h'.nodup
    simp only [h.met, List.mem_append, List.mem_cons] at h1 h2
    rw [List.nodup_append, List.nodup_cons]
    refine ⟨n1, ⟨fun hm => (h2 i ((e2 i).1 hm)) (.inr (.inl rfl)), n2⟩, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1 a ((e1 a).1 ha) (.inl rfl)
    · exact h2 a ((e2 a).1 hb) (.inl ((e1 a).1 ha))
  all j hj := by
    rcases List.mem_cons.1 hj with rfl | hj
    · simp [h'.met, h.met]
    · exact h'.all j hj
  closed j hj k hk := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with hj | hj | rfl
    · exact h'.closed j hj k hk
    · rw [h'.met]; exact List.mem_append_right _ (h.closed j hj k hk)
    · rw [h'.met]; exact List.mem_append_right _ (h.all k hk)
  caused := by
    refine caused_append.2 ⟨h.caused, fun j hj => ?_, ?_⟩
    · have hm := h.all j hj
      rw [h.met] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact .inl (List.mem_append_right _ ((h.same j).2 hm))
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact .inr (.refl _)
        · by_cases hq : j ∈ s.listed
          · exact .inl (List.mem_append_left _ hq)
          · exact .inr (ho j hm hq)
    · have := h'.caused
      rwa [h.listed] at this
  cycle u k w hv hw c hc hne := by
    have h1 := h'.cycle
    rcases split_append hv with ⟨w', rfl, rfl⟩ | ⟨u', hv₁, rfl⟩
    · refine ((h1 u k w' rfl ?_ c hc hne).append_left [i]).append_left new |> fun b => by
        simpa using b
      intro d hd
      refine hw d ?_
      simpa [h.met, or_assoc] using hd
    · rcases split_append hv₁ with ⟨w', rfl, rfl⟩ | ⟨u'', hv₂, rfl⟩
      · refine (h.cycle u' k w' rfl (fun d hd => hw d ?_) c hc hne).append_right _
        simpa [or_assoc] using hd
      · have : u'' = [] ∧ k = i ∧ w = [] := by
          cases u'' with
          | nil => simpa [eq_comm] using hv₂
          | cons x l => simp at hv₂
        obtain ⟨rfl, rfl, rfl⟩ := this
        rcases met_cycle h (by simpa using hw) hc.1 (.inl rfl) (.refl k) hc.2 with rfl | hm
        · exact absurd rfl hne
        · exact ⟨new, more, rfl, (h.same c).2 hm⟩

/-- **What a visit does.** `ho` says that the declarations met and not listed yet, which are being
visited, are those that led to `is`. -/
theorem visit_spec {n : Nat} (hn : ∀ i, ∀ j ∈ names i, j < n) (f : Nat) (is : List Nat)
    (s : Visit) : unmet n s.met ≤ f → (∀ i ∈ is, i < n) → (∀ j ∈ s.listed, j ∈ s.met) →
      (∀ o ∈ s.met, o ∉ s.listed → ∀ i ∈ is, Reaches names o i) →
      ∃ vs new, Visited names is s (visit names f is s) vs new := by
  fun_induction visit names f is s with
  | case1 => exact fun _ _ _ _ => ⟨[], [], .nil⟩
  | case2 i is s =>
    intro hf hi _ _
    refine ⟨[], [], rfl, by simp, by simp, by simp, .nil, fun j hj => ?_, by simp, trivial, by simp⟩
    refine Classical.byContradiction fun hm => ?_
    have := unmet_cons (hi j hj) hm
    omega
  | case3 f i is s hm ih =>
    intro hf hi hl ho
    obtain ⟨vs, new, h⟩ := ih hf (fun j hj => hi j (List.mem_cons_of_mem _ hj)) hl
      fun o h1 h2 j hj => ho o h1 h2 j (List.mem_cons_of_mem _ hj)
    refine ⟨vs, new, { h with all := fun j hj => ?_ }⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [h.met]; exact List.mem_append_right _ hm
    · exact h.all j hj
  | case4 f i is s hm r ih ih' =>
    intro hf hi hl ho
    have hin := hi i List.mem_cons_self
    have hu := unmet_cons hin hm
    have hoi := fun o h1 h2 => ho o h1 h2 i List.mem_cons_self
    obtain ⟨vs, new, h⟩ := ih (by simp only; omega) (hn i)
      (fun j hj => List.mem_cons_of_mem _ (hl j hj)) fun o h1 h2 j hj => by
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact .step hj (.refl j)
        · exact (hoi o h1 h2).trans (.step hj (.refl j))
    have hmet : r.met = vs ++ i :: s.met := h.met
    have hlist : r.listed = s.listed ++ new := h.listed
    obtain ⟨us, more, h'⟩ := ih' (by
        have := unmet_mono (n := n) (m := s.met) (m' := r.met) (by simp [hmet]; grind)
        simp only; omega)
      (fun j hj => hi j (List.mem_cons_of_mem _ hj))
      (fun j hj => by
        have := h.same j
        have := hl j
        simp only [hlist, hmet, List.mem_append, List.mem_cons, List.not_mem_nil] at hj ⊢
        grind)
      fun o h1 h2 j hj => by
        have := h.same o
        simp only [hlist, hmet, List.mem_append, List.mem_cons, List.not_mem_nil] at h1 h2
        exact ho o (by grind) (by grind) j (List.mem_cons_of_mem _ hj)
    exact ⟨_, _, .cons hm hoi h h'⟩

/-- A visit meets only declarations that are given or named. -/
theorem visit_bound {n : Nat} (hn : ∀ i, ∀ j ∈ names i, j < n) (f : Nat) (is : List Nat)
    (s : Visit) : (∀ i ∈ is, i < n) → (∀ i ∈ s.met, i < n) →
      ∀ i ∈ (visit names f is s).met, i < n := by
  fun_induction visit names f is s with
  | case1 | case2 => exact fun _ h => h
  | case3 f i is s hm ih => exact fun hi hs => ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)) hs
  | case4 f i is s hm r ih ih' =>
    intro hi hs
    refine ih' (fun j hj => hi j (List.mem_cons_of_mem _ hj)) (ih (hn i) fun j hj => ?_)
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hi j List.mem_cons_self
    · exact hs j hj

/-- The declarations in the order in which they are visited. -/
def visited (names : Nat → List Nat) (n : Nat) : List Nat := (visits names n).met.reverse

theorem visits_spec {n : Nat} (hn : ∀ i, ∀ j ∈ names i, j < n) :
    Visited names (List.range n) {} (visits names n) (visits names n).met
      (causesFirst names n) := by
  obtain ⟨vs, new, h⟩ := visit_spec hn n (List.range n) {}
    (Nat.le_trans (List.length_filter_le _ _) (by simp)) (by simp) (by simp) (by simp)
  have h1 : (visits names n).met = vs := h.met.trans (List.append_nil _)
  have h2 : causesFirst names n = new := h.listed.trans (List.nil_append _)
  rw [h1, h2]; exact h

theorem mem_causesFirst {n : Nat} (hn : ∀ i, ∀ j ∈ names i, j < n) {i : Nat} :
    i ∈ causesFirst names n ↔ i < n := by
  have h := visits_spec hn
  refine ⟨fun hi => ?_, fun hi => (h.same i).2 (h.all i (List.mem_range.2 hi))⟩
  exact visit_bound hn _ _ _ (by simp) (by simp) i ((h.same i).1 hi : i ∈ (visits names n).met)

/-- **Each declaration is listed once** (errors.order): the order hides none of them. -/
theorem causesFirst_perm {n : Nat} (hn : ∀ i, ∀ j ∈ names i, j < n) :
    (causesFirst names n).Perm (List.range n) :=
  (List.perm_ext_iff_of_nodup (visits_spec hn).nodup List.nodup_range).2 fun i => by
    rw [mem_causesFirst hn, List.mem_range]

/-- **A declaration comes after those it names** (errors.order), but for one that names it back,
directly or through others. -/
theorem causes_before {n : Nat} (hn : ∀ i, ∀ j ∈ names i, j < n) {a b : List Nat} {i j : Nat}
    (h : causesFirst names n = a ++ i :: b) (hj : j ∈ names i) : j ∈ a ∨ Reaches names j i := by
  have := (visits_spec hn).caused
  rw [h] at this
  simpa using this.split j hj

/-- **Of the declarations that name each other in a cycle, the first one visited comes last**
(errors.order): when none in the cycle of `i` is visited before it, all of them are listed before
it. -/
theorem cycle_last {n : Nat} (hn : ∀ i, ∀ j ∈ names i, j < n) {u w : List Nat} {i c : Nat}
    (h : visited names n = u ++ i :: w) (hu : ∀ c ∈ u, ¬Cyclic names i c)
    (hc : Cyclic names i c) (hne : c ≠ i) : Before c i (causesFirst names n) := by
  have hm : (visits names n).met = w.reverse ++ i :: u.reverse := by
    rw [← List.reverse_reverse (visits names n).met, ← visited, h]; simp
  exact (visits_spec hn).cycle _ i _ hm (by simpa using hu) c hc hne

/-- A visit of declarations that come after all those met, each of which names only itself and some
that come before it, lists them as they are. -/
theorem visit_plain (hp : ∀ i, ∀ j ∈ names i, j ≤ i) (k : Nat) : ∀ (m f : Nat), k ≤ f →
    visit names f (List.range' m k) ⟨(List.range m).reverse, List.range m⟩
      = ⟨(List.range (m + k)).reverse, List.range (m + k)⟩ := by
  induction k with
  | zero => intro m f _; simp [visit]
  | succ k ih =>
    intro m f hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hmet : ∀ (is : List Nat) (g : Nat) (s : Visit), (∀ j ∈ is, j ∈ s.met) →
        visit names g is s = s := by
      intro is
      induction is with
      | nil => intro g s _; simp [visit]
      | cons j is ih =>
        intro g s h
        cases g with
        | zero => simp [visit]
        | succ g =>
          rw [visit, ite_eq_left (h j List.mem_cons_self)]
          exact ih _ _ fun k hk => h k (List.mem_cons_of_mem _ hk)
    rw [List.range'_succ, visit, ite_eq_right (by simp)]
    simp only
    rw [hmet (names m) f _ fun j hj => ?_]
    · have := ih (m + 1) (f + 1) (by omega)
      rw [List.range_succ, List.reverse_append] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    · have := hp m j hj
      simp only [List.mem_cons, List.mem_reverse, List.mem_range]
      omega

/-- **Declarations that name none that comes after them stay in their order** (errors.order), which
is that of their files and positions. So only a cause moves another declaration. -/
theorem causesFirst_plain {n : Nat} (hp : ∀ i, ∀ j ∈ names i, j ≤ i) :
    causesFirst names n = List.range n := by
  have := visit_plain hp n 0 n (Nat.le_refl n)
  simp only [List.range_zero, List.reverse_nil, Nat.zero_add] at this
  rw [causesFirst, visits, List.range_eq_range']
  exact congrArg Visit.listed (this.trans (by rw [List.range_eq_range']))

end Stilt.Grammar.Reports
