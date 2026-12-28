import Stilt.Tasks.Order.Commute

/-!
# Every order of the threads' steps shows what the sequential run does

`same`: when the sequential run of a program ends, a run whose threads take their steps in any
order shows only what the sequential run shows, can go on until it ends, and has then shown all
of it, with the same status. `early`: when the sequential run never ends and never waits, what
any order shows, the sequential run shows too.
-/

namespace Stilt

namespace Order

variable {S C V : Type} {L : Lang S C V} {r r' : Run S C V}

/-- After `n` steps of the sequential run from `r`, the run has ended, and shows `s`. -/
def Ends (L : Lang S C V) (n : Nat) (r : Run S C V) (s : Option Nat × List String) : Prop :=
  (L.sequential n r).ended = true ∧ (L.sequential n r).shows = s

theorem sequential_ended : ∀ n, r.ended = true → L.sequential n r = r
  | 0, _ => rfl
  | n + 1, h => by
    rw [Lang.sequential, stepAt_ended h, Option.getD_none, sequential_ended n h]

theorem sequential_waits (h : L.stepAt (front r) r = none) : ∀ n, L.sequential n r = r
  | 0 => rfl
  | n + 1 => by rw [Lang.sequential, h, Option.getD_none, sequential_waits h n]

theorem sequential_next (h : L.stepAt (front r) r = some r') (n : Nat) :
    L.sequential (n + 1) r = L.sequential n r' := by rw [Lang.sequential, h, Option.getD_some]

theorem Ends.succ : ∀ {n : Nat} {r : Run S C V} {s : Option Nat × List String},
    Ends L n r s → Ends L (n + 1) r s
  | 0, r, s, h => by
    have hr : r.ended = true := h.1
    exact ⟨by rw [sequential_ended _ hr]; exact hr, by rw [sequential_ended _ hr]; exact h.2⟩
  | n + 1, r, s, h => by
    show Ends L (n + 1) ((L.stepAt (front r) r).getD r) s
    exact Ends.succ (n := n) h

/-- A run that hasn't ended, and whose sequential run ends, takes a step of its first thread that
hasn't ended: no order of the steps leads to a run where every thread waits. -/
theorem Ends.goes {n : Nat} {s : Option Nat × List String} (h : Ends L n r s)
    (ho : r.ended = false) : ∃ r', L.stepAt (front r) r = some r' := by
  cases hs : L.stepAt (front r) r with
  | some r' => exact ⟨r', rfl⟩
  | none =>
    have := h.1
    rw [sequential_waits hs, ho] at this; cases this

/-- **A step of any thread leaves what the sequential run comes to as it was.** -/
theorem Ends.step : ∀ {n : Nat} {r r' : Run S C V} {i : Nat} {s : Option Nat × List String},
    Named r.threads → Ends L n r s → L.stepAt i r = some r' → Ends L n r' s
  | n, r, r', i, s, hn, h, hs => by
    have ho : r.ended = false := by
      cases ho : r.ended with
      | false => rfl
      | true => rw [stepAt_ended ho] at hs; cases hs
    cases n with
    | zero => rw [show r.ended = true from h.1] at ho; cases ho
    | succ n =>
      obtain ⟨r₁, h₁⟩ := h.goes ho
      have hr₁ : Ends L n r₁ s := by
        have := h
        unfold Ends at this
        rwa [sequential_next h₁] at this
      by_cases hi : i = front r
      · subst hi
        rw [h₁] at hs; cases hs
        exact hr₁.succ
      · obtain ⟨_, r₃, h₃, ⟨j, hj⟩ | ⟨h₁o, ho', ht⟩⟩ := commute hn hi h₁ hs
        · have := Ends.step (stepAt_named hn h₁) hr₁ hj
          unfold Ends
          rwa [sequential_next h₃]
        · have e₁ : r₁.ended = true := by simp [Run.ended, h₁o]
          have e₃ : r₃.ended = true := by simp [Run.ended, ho', h₁o]
          have : r₁.shows = s := by have := hr₁.2; rwa [sequential_ended _ e₁] at this
          unfold Ends
          rw [sequential_next h₃, sequential_ended _ e₃]
          exact ⟨e₃, by rw [← this, Run.shows, Run.shows, ho', ht]⟩

/-! ## What shows only grows -/

theorem shown_append {b x : List (Thread S V)} (hb : b.all (·.over) = true) :
    shown (b ++ x) = (b.flatMap (·.text)) ++ shown x := by
  induction b with
  | nil => rfl
  | cons t b ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hb
    simp only [List.cons_append, shown, hb.1, ↓reduceIte, ih hb.2, List.flatMap_cons,
      List.append_assoc]

/-- A step of the first thread that hasn't ended only adds to what shows. -/
theorem front_grows (h : L.stepAt (front r) r = some r') :
    shown r.threads <+: shown r'.threads := by
  obtain ⟨b, t, a, new, w, st, _, ht, hl, hs, rfl⟩ := stepAt_iff.1 h
  obtain ⟨s, hc⟩ := step_going hs
  have hto := over_going hc
  obtain ⟨b', f, a', he, hl', hb, _⟩ := front_split (r := r) (by simp [ht, hto])
  obtain ⟨rfl, he⟩ := List.append_inj (he.symm.trans ht) (hl'.trans hl.symm)
  cases he
  rw [ht, List.append_assoc, shown_append hb, shown_append hb]
  refine (List.prefix_append_right_inj _).2 ?_
  simp only [shown, hto, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  simp only [Lang.step, hc] at hs
  split at hs
  · cases hs; simp [shown, Thread.over]
  · rw [hb] at hs; cases hs; simp [shown, Thread.over]
  · split at hs
    · cases hs; simp [shown, Thread.over]
    · cases hs
  · cases hs; simp [shown, Thread.over]
  · obtain ⟨v, _, he⟩ := Option.map_eq_some_iff.1 hs; cases he; simp [shown, Thread.over]
  · cases hs; simp [shown, Thread.over]
  · rw [hb] at hs; cases hs; simp [shown, hto]

theorem sequential_grows : ∀ (n : Nat) (r : Run S C V),
    shown r.threads <+: shown (L.sequential n r).threads
  | 0, _ => List.prefix_refl _
  | n + 1, r => by
    cases hs : L.stepAt (front r) r with
    | none => rw [sequential_waits hs]; exact List.prefix_refl _
    | some r' => rw [sequential_next hs]; exact (front_grows hs).trans (sequential_grows n r')

/-! ## Any schedule -/

theorem Ends.run {n : Nat} {s : Option Nat × List String} : ∀ (sched : List Nat) {r : Run S C V},
    Named r.threads → Ends L n r s → Ends L n (L.run sched r) s
  | [], _, _, h => h
  | i :: is, r, hn, h => by
    cases hs : L.stepAt i r with
    | none => rw [Lang.run, hs]; exact Ends.run is hn h
    | some r' => rw [Lang.run, hs]; exact Ends.run is (stepAt_named hn hs) (h.step hn hs)

theorem begin_named (main : S) (w : World C) : Named (begin (V := V) main w).threads :=
  List.pairwise_singleton _ _

/-- **A program shows the same under `task.threads()` as in its sequential run**
(tasks.same-output-under-every-handler, shared.when-order). Suppose that the sequential run of
`main` ends, after `n` steps. Then, whatever steps its threads have taken, in whatever order
(`sched`):

- what has gone out is a part, from the start, of what the sequential run writes;
- if the run has ended, it wrote all of that, and ended with the same status;
- otherwise its first thread that hasn't ended can go on, and `n` steps of it at most end the
  run. So no `when`, no read and no `await` waits for ever.

A program is any code whose steps are those of `Act`. That the model's evaluator is one isn't
stated: it runs a task whole. Missing from tasks.same-output-under-every-handler: programs of the
calculus as the threads' code, and raises in a scope (tasks.scope-failure). -/
theorem same (main : S) (w : World C) (n : Nat)
    (h : (L.sequential (V := V) n (begin main w)).ended = true) (sched : List Nat) :
    let s := (L.sequential n (begin main w)).shows
    let r := L.run sched (begin main w)
    shown r.threads <+: s.2 ∧ (r.ended = true → r.shows = s) ∧
      (r.ended = false → (L.stepAt (front r) r).isSome) ∧
        (L.sequential n r).ended = true ∧ (L.sequential n r).shows = s := by
  intro s r
  have hr : Ends L n r s := Ends.run sched (begin_named main w) ⟨h, rfl⟩
  refine ⟨?_, fun he => ?_, fun he => ?_, hr⟩
  · rw [← hr.2]; exact sequential_grows n r
  · have := hr.2; rwa [sequential_ended _ he] at this
  · obtain ⟨r', h⟩ := hr.goes he; rw [h]; rfl

/-! ## Programs that never end -/

/-- A run whose sequential run ends or goes on, at each of its points: it never waits. -/
def Goes (L : Lang S C V) (r : Run S C V) : Prop :=
  ∀ n, (L.sequential n r).ended = true ∨
    (L.stepAt (front (L.sequential n r)) (L.sequential n r)).isSome

theorem Goes.next (h : Goes L r) (hs : L.stepAt (front r) r = some r') : Goes L r' := fun n => by
  have := h (n + 1); rwa [sequential_next hs] at this

/-- A step of any thread leads to a run whose sequential run never waits either, and shows no more
than the sequential run came to show. -/
theorem Goes.step : ∀ (m : Nat) {r r' : Run S C V} {i : Nat}, Named r.threads → Goes L r →
    L.stepAt i r = some r' →
      ((L.sequential m r').ended = true ∨
        (L.stepAt (front (L.sequential m r')) (L.sequential m r')).isSome) ∧
      ∃ m', shown (L.sequential m r').threads <+: shown (L.sequential m' r).threads
  | m, r, r', i, hn, hg, hs => by
    have ho : r.ended = false := by
      cases ho : r.ended with
      | false => rfl
      | true => rw [stepAt_ended ho] at hs; cases hs
    obtain ⟨r₁, h₁⟩ : ∃ r₁, L.stepAt (front r) r = some r₁ := by
      rcases hg 0 with h | h
      · rw [show r.ended = true from h] at ho; cases ho
      · exact Option.isSome_iff_exists.1 h
    by_cases hi : i = front r
    · subst hi
      rw [h₁] at hs; cases hs
      exact ⟨hg.next h₁ m, m + 1, by rw [sequential_next h₁]; exact List.prefix_refl _⟩
    · obtain ⟨hsh, r₃, h₃, h⟩ := commute hn hi h₁ hs
      cases m with
      | zero =>
        exact ⟨.inr (by show (L.stepAt (front r') r').isSome; rw [h₃]; rfl), 0,
          by show shown r'.threads <+: shown r.threads; rw [hsh]; exact List.prefix_refl _⟩
      | succ m =>
        rw [sequential_next h₃]
        rcases h with ⟨j, hj⟩ | ⟨h₁o, ho', ht⟩
        · obtain ⟨hw, m', hm'⟩ := Goes.step m (stepAt_named hn h₁) (hg.next h₁) hj
          exact ⟨hw, m' + 1, by rw [sequential_next h₁]; exact hm'⟩
        · have e₃ : r₃.ended = true := by simp [Run.ended, ho', h₁o]
          rw [sequential_ended _ e₃]
          exact ⟨.inl e₃, 1, by
            rw [sequential_next h₁, ht]; exact List.prefix_refl _⟩

/-- **What a program shows before it ends, if it ever does.** When its sequential run never waits,
what its threads have shown after any steps in any order, the sequential run comes to show. -/
theorem early : ∀ (sched : List Nat) {r : Run S C V}, Named r.threads → Goes L r →
    ∀ m, ∃ m', shown (L.sequential m (L.run sched r)).threads <+: shown (L.sequential m' r).threads
  | [], _, _, _, m => ⟨m, List.prefix_refl _⟩
  | i :: is, r, hn, hg, m => by
    cases hs : L.stepAt i r with
    | none => rw [Lang.run, hs]; exact early is hn hg m
    | some r' =>
      rw [Lang.run, hs]
      obtain ⟨m₁, h₁⟩ := early is (stepAt_named hn hs) (fun k => (Goes.step k hn hg hs).1) m
      obtain ⟨m₂, h₂⟩ := (Goes.step m₁ hn hg hs).2
      exact ⟨m₂, h₁.trans h₂⟩

end Order

end Stilt
