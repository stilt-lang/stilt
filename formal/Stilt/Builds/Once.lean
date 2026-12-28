import Stilt.Builds.Calls

/-!
# One uniqueness test for a loop

A write tests whether something else holds each list on its path, and copies it first when
something does. `Once` says which tests a pass may leave out, and where it may add one: a test
before a loop, of a place that holds a list, makes the tests inside it needless as long as nothing
in the loop shares the list again. `exec_agrees` proves that code so changed does over the heap
what the code that it was made of means over values.
-/

namespace Stilt

namespace Builds

/-- A statement with every test in, and a buffer of its own for each copy. -/
def Stmt.tested : Stmt → Stmt
  | .store x path a chk _ => .store x path a chk 0
  | .push x path a chk _ => .push x path a chk 0
  | .refill d x path chk => .get d x path chk
  | st => st

/-- What a fact follows from: itself, or, for a place that holds a list, that the list is held
alone. -/
def Implied (F : List Fact) (f : Fact) : Prop := f ∈ F ∨ f.claim = .list ∧ ⟨.sole, f.x, f.path⟩ ∈ F

/-- `Once F L c c' G`: where the facts `F` are true, the pass may make `c'` of `c`; the facts `G`
are true at its end, and those of `L k` at each jump to `k`. -/
inductive Once : List Fact → (Label → List Fact) → Code → Code → List Fact → Prop where
  | skip {F L} : Once F L .skip .skip F
  /-- A statement, with the tests of lists held alone left out, or a copy put in the buffer of
  one. -/
  | stmt {F L G st st'} (hs : st'.tested = st.tested) (ha : st'.allowed F = true)
      (hk : ∀ f ∈ G, Known F st' f) : Once F L (.stmt st) (.stmt st') G
  /-- A test added, of a place that holds a list. -/
  | test {F L F' G c c' x path} (hl : ⟨.list, x, path⟩ ∈ F)
      (hk : ∀ f ∈ F', Known F (.unique x path) f) (hc : Once F' L c c' G) :
      Once F L c (.stmt (.unique x path) ;; c') G
  | seq {F L F' G a a' b b'} (ha : Once F L a a' F') (hb : Once F' L b b' G) :
      Once F L (a ;; b) (a' ;; b') G
  | ite {F L G c a a' b b'} (ha : Once F L a a' G) (hb : Once F L b b' G) :
      Once F L (.ite c a b) (.ite c a' b') G
  | block {F L G k c c'} (hc : Once F (fun j => if j = k then G else L j) c c' G) :
      Once F L (.block k c) (.block k c') G
  /-- A loop, whose facts each turn gives back to the next. -/
  | loop {F L G c c'} (hc : Once F L c c' F) : Once F L (.loop c) (.loop c') G
  | br {F L G k} (hk : ∀ f ∈ L k, f ∈ F) : Once F L (.br k) (.br k) G
  | call {F L G f refs args} (hk : ∀ g ∈ G, g ∈ F ∧ callKeeps refs args g = true) :
      Once F L (.call f refs args) (.call f refs args) G
  | weaken {F L F' G G' c c'} (hf : ∀ f ∈ F', Implied F f) (hg : ∀ f ∈ G, Implied G' f)
      (hc : Once F' L c c' G') : Once F L c c' G

/-- A program whose functions the pass changed, each from what its signature says. -/
structure OnceProg (p p' : Prog) : Prop where
  size : p.length = p'.length
  fns : ∀ (i : Nat) (g g' : Fn), p[i]? = some g → p'[i]? = some g' → g'.lists = g.lists ∧
    ∃ G, Once (g.lists.map fun x => ⟨.list, x, []⟩) (fun _ => []) g.body g'.body G

/-- States that agree after a step from `s`, with the facts `G`. -/
def After (G : List Fact) (ex : List Pair) (s s' : HState) (v' : VState) : Prop :=
  Rel [] s' v' ex ∧ Keeps s.heap s'.heap ex ∧ ∀ f ∈ G, f.Holds s' v'

/-- Runs that agree: they end alike and have shown the same, and when they go on, so do their
states. -/
def Agree (L : Label → List Fact) (G : List Fact) (ex : List Pair) (s : HState) (o' : Out HState)
    (o : Out VState) : Prop :=
  o'.how = o.how ∧ o'.state.world = o.state.world ∧
    match o.how with
    | .next => After G ex s o'.state o.state
    | .leave k => After (L k) ex s o'.state o.state
    | _ => True

theorem step_tested {st st' : Stmt} (h : st'.tested = st.tested) (v : VState) :
    ByValue.step st' v = ByValue.step st v := by
  have key : ∀ st : Stmt, ByValue.step st v = ByValue.step st.tested v := fun st => by
    cases st <;> rfl
  rw [key st', key st, h]

theorem Implied.holds {F : List Fact} {s : HState} {v : VState} {ex : List Pair} {f : Fact}
    (h : Implied F f) (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) : f.Holds s v := by
  rcases h with h | ⟨hc, h⟩
  · exact hF f h
  · have := hF _ h
    simp only [Fact.Holds] at this
    simp only [Fact.Holds, hc]
    rw [r.nums_eq] at this
    exact this.isList .proved (r.reads f.x)

theorem Agree.from {L : Label → List Fact} {G : List Fact} {ex : List Pair} {s s₁ : HState}
    {o' : Out HState} {o : Out VState} (h : Agree L G ex s₁ o' o)
    (hk : Keeps s.heap s₁.heap ex) : Agree L G ex s o' o := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, h₂, ?_⟩
  cases ho : o.how <;> rw [ho] at h₃
  case next => exact ⟨h₃.1, hk.trans h₃.2.1, h₃.2.2⟩
  case leave => exact ⟨h₃.1, hk.trans h₃.2.1, h₃.2.2⟩
  all_goals trivial

theorem Agree.andThen {L : Label → List Fact} {F G : List Fact} {ex : List Pair} {s : HState}
    {o' : Out HState} {o : Out VState} {f' : HState → Out HState} {f : VState → Out VState}
    (h : Agree L F ex s o' o)
    (hf : ∀ s₁ v₁, Rel [] s₁ v₁ ex → (∀ g ∈ F, g.Holds s₁ v₁) → Agree L G ex s₁ (f' s₁) (f v₁)) :
    Agree L G ex s (o'.andThen f') (o.andThen f) := by
  obtain ⟨how', s'⟩ := o'
  obtain ⟨how, v'⟩ := o
  obtain ⟨hh, hw, hm⟩ := h
  simp only at hh hw hm
  subst hh
  cases how' with
  | next =>
    obtain ⟨r, hk, hF⟩ := hm
    exact (hf s' v' r hF).from hk
  | leave k => exact ⟨rfl, hw, hm⟩
  | panic => exact ⟨rfl, hw, trivial⟩
  | fault => exact ⟨rfl, hw, trivial⟩
  | more => exact ⟨rfl, hw, trivial⟩

theorem Agree.leaving {L : Label → List Fact} {G : List Fact} {ex : List Pair} {s : HState}
    {o' : Out HState} {o : Out VState} {k : Label}
    (h : Agree (fun j => if j = k then G else L j) G ex s o' o) :
    Agree L G ex s (o'.leaving k) (o.leaving k) := by
  obtain ⟨how', s'⟩ := o'
  obtain ⟨how, v'⟩ := o
  obtain ⟨hh, hw, hm⟩ := h
  simp only at hh hw hm
  subst hh
  cases how' with
  | leave j =>
    by_cases hj : j = k
    · simp only [hj, ite_true] at hm
      simp only [Out.leaving, hj, ite_true]
      exact ⟨rfl, hw, hm⟩
    · simp only [hj, ite_false] at hm
      simp only [Out.leaving, hj, ite_false]
      exact ⟨rfl, hw, hm⟩
  | next => exact ⟨rfl, hw, hm⟩
  | panic => exact ⟨rfl, hw, trivial⟩
  | fault => exact ⟨rfl, hw, trivial⟩
  | more => exact ⟨rfl, hw, trivial⟩

/-- What a call of the changed program must do for its caller's facts. -/
def CallsAgree (call' : Nat → List Var → List Opd → HState → Out HState)
    (call : Nat → List Var → List Opd → VState → Out VState) : Prop :=
  ∀ (L : Label → List Fact) (F G : List Fact) f refs args s v ex, Rel [] s v ex →
    (∀ g ∈ F, g.Holds s v) → (∀ g ∈ G, g ∈ F ∧ callKeeps refs args g = true) →
    Agree L G ex s (call' f refs args s) (call f refs args v)

theorem Steps.agree {L : Label → List Fact} {P : Fact → Prop} {G : List Fact} {ex : List Pair}
    {s : HState} {v : VState} {o' : Except Stop HState} {o : Except Stop VState}
    (h : Steps P ex s o' o) (r : Rel [] s v ex) (hG : ∀ f ∈ G, P f) :
    Agree L G ex s (settle s o') (settle v o) := by
  unfold Steps at h
  cases o with
  | error e =>
    rw [h]
    refine ⟨rfl, r.world, ?_⟩
    cases e <;> exact trivial
  | ok v' =>
    obtain ⟨s', rfl, r', hk, hf⟩ := h
    exact ⟨rfl, r'.world, r', hk, fun f hf' => hf f (hG f hf')⟩

/-- The test of a place that holds a list changes no value. -/
theorem modify_same {is : List Int64} {v : Val} {vs : List Val} {chk : Check}
    (h : Val.look chk is v = .ok (.list vs)) : Val.modify chk Val.same is v = .ok v := by
  induction is generalizing v with
  | nil => cases Except.ok.inj h; rfl
  | cons i is ih =>
    simp only [Val.look, Val.modify] at h ⊢
    cases hk : slot? i v.items.length with
    | none => rw [hk] at h; cases h
    | some k =>
      simp only [hk] at h
      have hlt := slot?_lt hk
      simp only [ih h]
      cases v with
      | num n => simp [Val.items] at hlt
      | list us =>
        simp only [Val.items] at hlt ⊢
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.set_getElem_self]

theorem test_same {v : VState} {x : Var} {path : List Atom} {vs : List Val}
    (h : Val.look .proved (ByValue.nums v path) (look v.vars x) = .ok (.list vs)) :
    ByValue.step (.unique x path) v = .ok v := by
  have hx : x < v.vars.length := by
    rcases Nat.lt_or_ge x v.vars.length with hx | hx
    · exact hx
    · rw [look_out _ _ hx] at h
      cases hp : ByValue.nums v path with
      | nil => rw [hp] at h; cases h
      | cons i is =>
        rw [hp] at h
        have : slot? i (Val.items (default : Val)).length = none := slot?_zero i
        simp only [Val.look, this] at h
        cases h
  simp only [ByValue.step, ByValue.change, modify_same h, ByValue.set, put_look _ _ hx]

/-- A loop whose every turn agrees agrees. -/
theorem iter_agrees {L : Label → List Fact} {F G : List Fact} {ex : List Pair}
    {f' : HState → Out HState} {f : VState → Out VState}
    (h : ∀ s v ex, Rel [] s v ex → (∀ g ∈ F, g.Holds s v) → Agree L F ex s (f' s) (f v)) (m : Nat) :
    ∀ s v, Rel [] s v ex → (∀ g ∈ F, g.Holds s v) → Agree L G ex s (iter f' m s) (iter f m v) := by
  induction m with
  | zero => exact fun s v r _ => ⟨rfl, r.world, trivial⟩
  | succ m ih => exact fun s v r hF => (h s v ex r hF).andThen fun s₁ v₁ r₁ h₁ => ih s₁ v₁ r₁ h₁

/-- **Code that the pass changed agrees with what it was made of.** -/
theorem exec_agrees {call' : Nat → List Var → List Opd → HState → Out HState}
    {call : Nat → List Var → List Opd → VState → Out VState} (hcall : CallsAgree call' call)
    (n : Nat) {F : List Fact} {L : Label → List Fact} {c c' : Code} {G : List Fact}
    (h : Once F L c c' G) : ∀ (s : HState) (v : VState) (ex : List Pair), Rel [] s v ex →
      (∀ f ∈ F, f.Holds s v) →
      Agree L G ex s (Counted.machine.exec call' n c' s) (ByValue.machine.exec call n c v) := by
  induction h with
  | skip => exact fun s v ex r hF => ⟨rfl, r.world, r, .refl _ _, hF⟩
  | stmt hs ha hk =>
    intro s v ex r hF
    have := step_agrees r hF _ ha
    rw [step_tested hs] at this
    exact this.agree r hk
  | @test F L F' G c c' x path hl hk _ ih =>
    intro s v ex r hF
    obtain ⟨vs, hvs⟩ := hF _ hl
    have h := step_agrees r hF (.unique x path) rfl
    rw [test_same hvs] at h
    obtain ⟨s', hs, r', hkeep, hf⟩ := h
    have : Counted.machine.exec call' n (.stmt (.unique x path) ;; c') s =
        Counted.machine.exec call' n c' s' := by
      simp only [Machine.exec]
      rw [show Counted.machine.step (.unique x path) s = .ok s' from hs]
      rfl
    rw [this]
    exact (ih s' v ex r' fun f h => hf f (hk f h)).from hkeep
  | seq _ _ iha ihb =>
    intro s v ex r hF
    exact (iha s v ex r hF).andThen fun s₁ v₁ r₁ h₁ => ihb s₁ v₁ ex r₁ h₁
  | @ite F L G c a a' b b' _ _ iha ihb =>
    intro s v ex r hF
    have ht : Counted.machine.test c s = ByValue.machine.test c v := by
      change (c.eval (Counted.num s) != 0) = (c.eval (ByValue.num v) != 0)
      rw [r.eval_eq]
    simp only [Machine.exec, ht]
    cases ByValue.machine.test c v with
    | true => exact iha s v ex r hF
    | false => exact ihb s v ex r hF
  | block _ ih => exact fun s v ex r hF => (ih s v ex r hF).leaving
  | @loop F L G c c' _ ih =>
    intro s v ex r hF
    simp only [Machine.exec]
    exact iter_agrees ih n s v r hF
  | br hk => exact fun s v ex r hF => ⟨rfl, r.world, r, .refl _ _, fun f hf => hF f (hk f hf)⟩
  | call hk => exact fun s v ex r hF => hcall _ _ _ _ _ _ s v ex r hF hk
  | weaken hf hg _ ih =>
    intro s v ex r hF
    obtain ⟨h₁, h₂, h₃⟩ := ih s v ex r fun f h => (hf f h).holds r hF
    refine ⟨h₁, h₂, ?_⟩
    generalize ByValue.machine.exec call n _ v = o at *
    cases ho : o.how <;> rw [ho] at h₃
    case next => exact ⟨h₃.1, h₃.2.1, fun f h => (hg f h).holds h₃.1 h₃.2.2⟩
    all_goals exact h₃

end Builds

end Stilt
