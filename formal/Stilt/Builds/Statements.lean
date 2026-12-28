import Stilt.Builds.Facts

/-!
# Each statement agrees

A statement over the heap does what it means over values, and leaves true the facts that
`Stmt.keeps` and `Stmt.makes` give.
-/

namespace Stilt

namespace Builds

theorem Steps.mono {P Q : Fact → Prop} {ex : List Pair} {s : HState} {o' : Except Stop HState}
    {o : Except Stop VState} (h : Steps P ex s o' o) (hq : ∀ f, Q f → P f) :
    Steps Q ex s o' o := by
  unfold Steps at h ⊢
  cases o with
  | error e => exact h
  | ok v' =>
    obtain ⟨s', hs, r, hk, hf⟩ := h
    exact ⟨s', hs, r, hk, fun f h => hf f (hq f h)⟩

/-- What is known after a statement, given what was known before. -/
def Known (F : List Fact) (st : Stmt) (f : Fact) : Prop :=
  f ∈ F ∧ st.keeps f = true ∨ st.makes F f = true

instance (F : List Fact) (st : Stmt) (f : Fact) : Decidable (Known F st f) :=
  inferInstanceAs (Decidable (_ ∧ _ ∨ _))

/-- What `Stmt.keeps` says of a statement that only sets a variable. -/
theorem Stmt.keeps_iff (st : Stmt) (f : Fact) : st.keeps f = true ↔
    (∀ y ∈ pathVars f.path, y ∉ st.defs) ∧
      (f.claim = .sole → st.keepsSole f.x f.path = true) ∧ (f.claim = .list → f.x ∉ st.defs) := by
  unfold Stmt.keeps
  cases hc : f.claim <;> simp

variable {F : List Fact} {ex : List Pair} {s : HState} {v : VState}

/-- A statement that sets `d` to a number. -/
theorem number_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) {st : Stmt} {d : Var}
    (hd : st.defs = [d]) (hs : ∀ x p, st.keepsSole x p = decide (x ∉ st.defs))
    (hm : ∀ f, st.makes F f = false) (n : Int64) :
    Steps (Known F st) ex s (.ok (Counted.set s d (.num n))) (.ok (ByValue.set v d (.num n))) := by
  have r₁ : Rel [(.num n, .num n)] s v ex := ⟨r.size, r.good.addNum n, r.world⟩
  refine (set_agrees (d := d) r₁ (.refl ex s v)).mono fun f hf => ?_
  rcases hf with ⟨hf, hk⟩ | hf
  · obtain ⟨hp, hk, hl⟩ := (st.keeps_iff f).1 hk
    rw [hs] at hk
    rw [hd] at hp hk hl
    have hx : f.x ∉ [d] := by
      cases hc : f.claim with
      | sole => simpa using hk hc
      | list => exact hl hc
    exact ⟨hp, .inl ⟨hF f hf, hx, fun _ => .inl (by simp)⟩⟩
  · rw [hm] at hf; cases hf

/-- `d = a`. -/
theorem assign_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (d : Var) (a : Opd) :
    Steps (Known F (.set d a)) ex s (Counted.step (.set d a) s) (ByValue.step (.set d a) v) := by
  obtain ⟨r₁, o₁⟩ := r.operand a
  refine (set_agrees (d := d) r₁ o₁).mono fun f hf => ?_
  rcases hf with ⟨hf, hk⟩ | hf
  · obtain ⟨hp, hk, hl⟩ := ((Stmt.set d a).keeps_iff f).1 hk
    simp only [Stmt.keepsSole, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨hp, .inl ⟨hF f hf, ?_, fun hc => .inl (hk hc).2⟩⟩
    cases hc : f.claim with
    | sole =>
      have := hk hc
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => this.2 (a.taken_touched _ h), this.1⟩
    | list => exact hl hc
  · have key : ∀ y, (Counted.operand s a, ByValue.operand v a) =
        (Counted.operand s a, ByValue.operand v a) → (ByValue.operand v a).1 = look v.vars y →
        (f.claim = .list ∧ f.x = d ∧ f.path = []) ∧ (⟨.list, y, []⟩ : Fact) ∈ F →
        (∀ y ∈ pathVars f.path, y ∉ a.taken ++ [d]) ∧ f.x = d ∧ f.path = [] ∧
          (ByValue.operand v a).1.isList = true ∧ f.claim = .list := by
      rintro y _ hy ⟨⟨hc, hx, hp⟩, hm⟩
      obtain ⟨vs, hvs⟩ := hF _ hm
      refine ⟨by simp [hp, pathVars], hx, hp, ?_, hc⟩
      have : look v.vars y = .list vs := Except.ok.inj hvs
      rw [hy, this]; rfl
    have : (∀ y ∈ pathVars f.path, y ∉ a.taken ++ [d]) ∧ f.x = d ∧ f.path = [] ∧
        (ByValue.operand v a).1.isList = true ∧ f.claim = .list := by
      cases a with
      | num n => simp [Stmt.makes] at hf
      | copy y => exact key y rfl rfl (by simpa [Stmt.makes, and_assoc] using hf)
      | take y => exact key y rfl rfl (by simpa [Stmt.makes, and_assoc] using hf)
    obtain ⟨hp, hx, hpath, hl, hc⟩ := this
    exact ⟨hp, .inr ⟨hx, hpath, by rw [hc]; exact hl⟩⟩

/-- `d = []`. -/
theorem new_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (d : Var) :
    Steps (Known F (.new d)) ex s (Counted.step (.new d) s) (ByValue.step (.new d) v) := by
  obtain ⟨g, hk, hs⟩ := Good.alloc (is := []) r.good
  have r₁ : Rel [((alloc s.heap []).2, .list [])] { s with heap := (alloc s.heap []).1 } v ex :=
    ⟨r.size, g, r.world⟩
  have o₁ : Only [] [] ex s v { s with heap := (alloc s.heap []).1 } v := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun y _ is h => ?_, hk.sub fun p hm => by simp [hm]⟩
    rcases mem_frame r.size y with hm | ⟨h₁, _⟩
    · exact (hk (look s.vars y, look v.vars y) (by simp [hm])).2 is h
    · rw [h₁] at h; exact h.num.elim
  refine (set_agrees (d := d) r₁ o₁).mono fun f hf => ?_
  rcases hf with ⟨hf, hk⟩ | hf
  · obtain ⟨hp, hk, hl⟩ := ((Stmt.new d).keeps_iff f).1 hk
    simp only [Stmt.keepsSole, decide_eq_true_eq] at hk
    refine ⟨hp, .inl ⟨hF f hf, ?_, fun _ => .inl (by simp)⟩⟩
    cases hc : f.claim with
    | sole => exact hk hc
    | list => exact hl hc
  · simp only [Stmt.makes, Bool.and_eq_true, decide_eq_true_eq] at hf
    refine ⟨by simp [hf.2, pathVars], .inr ⟨hf.1, hf.2, ?_⟩⟩
    cases f.claim with
    | sole => exact hs
    | list => rfl

/-- `d = x[path]`, which counts a reference more to the element. -/
theorem get_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (d y : Var) (q : List Atom)
    (chk : Check) : Steps (Known F (.get d y q chk)) ex s (Counted.step (.get d y q chk) s)
      (ByValue.step (.get d y q chk) v) := by
  have := look_agrees chk (ByValue.nums v q) (r.reads y)
  simp only [Counted.step, ByValue.step, r.nums_eq q]
  cases hv : Val.look chk (ByValue.nums v q) (look v.vars y) with
  | error e => rw [hv] at this; simp only [this]; rfl
  | ok u =>
    rw [hv] at this
    obtain ⟨e, he, hr, ha⟩ := this
    simp only [he]
    have g := r.good.takeVar r.size y
    obtain ⟨r₁, o₁⟩ := r.share y hr
      (fun a b hb hea ps hc hq => hc.at g hq (by rw [hb, hea] at ha; exact ha))
      fun n a hn hea => by rw [hn, hea] at ha; exact ha.num
    refine (set_agrees (d := d) r₁ o₁).mono fun f hf => ?_
    rcases hf with ⟨hf, hk⟩ | hf
    · obtain ⟨hp, hk, hl⟩ := ((Stmt.get d y q chk).keeps_iff f).1 hk
      simp only [Stmt.keepsSole, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
      refine ⟨hp, .inl ⟨hF f hf, ?_, fun hc => ?_⟩⟩
      · cases hc : f.claim with
        | sole => simpa using (hk hc).1
        | list => exact hl hc
      · by_cases hx : f.x = y
        · have h := hF f hf
          simp only [Fact.Holds, hc] at h
          refine .inr (hx ▸ g.dup_above (hx ▸ h) ?_ ha)
          rw [nums_length]
          simpa [ByValue.nums] using (hk hc).2.resolve_left (fun h => h hx)
        · exact .inl (by simpa using hx)
    · simp [Stmt.makes] at hf

/-- What reading at a path gives doesn't depend on its check. -/
theorem look_chk {chk : Check} {is : List Int64} {v u : Val}
    (h : Val.look chk is v = .ok u) : Val.look .proved is v = .ok u := by
  induction is generalizing v with
  | nil => exact h
  | cons i is ih =>
    simp only [Val.look] at h ⊢
    split at h
    · exact ih h
    · cases h

/-- `d = x[path]`, in the buffer that `d` holds alone. -/
theorem refill_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (d y : Var) (q : List Atom)
    (chk : Check) (ha : (Stmt.refill d y q chk).allowed F = true) :
    Steps (Known F (.refill d y q chk)) ex s (Counted.step (.refill d y q chk) s)
      (ByValue.step (.refill d y q chk) v) := by
  have hsole : Sole s.heap (look s.vars d) [] :=
    hF ⟨.sole, d, []⟩ (by simpa [Stmt.allowed] using ha)
  have hlook := look_agrees chk (ByValue.nums v q) (r.reads y)
  simp only [Counted.step, ByValue.step, r.nums_eq q]
  cases hv : Val.look chk (ByValue.nums v q) (look v.vars y) with
  | error e => rw [hv] at hlook; simp only [hlook]; rfl
  | ok u =>
    rw [hv] at hlook
    obtain ⟨e, he, hr, hat⟩ := hlook
    simp only [he]
    cases e with
    | num n =>
      cases hr.ofNum
      have r₁ : Rel [(.num n, .num n)] s v ex := ⟨r.size, r.good.addNum n, r.world⟩
      refine (set_agrees (d := d) r₁ (.refl ex s v)).mono fun f hf => ?_
      rcases hf with ⟨hf, hk⟩ | hf
      · obtain ⟨hp, hk, hl⟩ := ((Stmt.refill d y q chk).keeps_iff f).1 hk
        refine ⟨hp, .inl ⟨hF f hf, ?_, fun _ => .inl (by simp)⟩⟩
        cases hc : f.claim with
        | sole =>
          have := hk hc
          simp only [Stmt.keepsSole, Bool.and_eq_true, decide_eq_true_eq] at this
          simpa using this.1
        | list => exact hl hc
      · -- A place that is known to hold a list holds no number.
        simp only [Stmt.makes, Bool.and_eq_true, decide_eq_true_eq] at hf
        obtain ⟨vs, hvs⟩ := hF _ hf.2
        cases (look_chk hv).symm.trans hvs
    | ref b =>
      obtain ⟨cb, vs, hcb, rfl, hlen, hall⟩ := hr.items
      cases hd : look s.vars d with
      | num n => rw [hd] at hsole; exact hsole.elim
      | ref a =>
        simp only
        rw [hd] at hsole
        obtain ⟨r', o', hs', halone⟩ := r.refill hd hsole hat hcb hlen hall
        refine ⟨_, rfl, r', o'.keeps, fun f hf => ?_⟩
        rcases hf with ⟨hf, hk⟩ | hf
        · obtain ⟨hp, hk, hl⟩ := ((Stmt.refill d y q chk).keeps_iff f).1 hk
          by_cases hc : f.claim = .sole
          · have hkeep := hk hc
            simp only [Stmt.keepsSole, Bool.and_eq_true, Bool.or_eq_true,
              decide_eq_true_eq] at hkeep
            by_cases hx : f.x = y
            · have hlt := hkeep.2.resolve_left fun h => h hx
              have h := hF f hf
              simp only [Fact.Holds, hc] at h ⊢
              rw [(o'.nums f.path hp).1, o'.word f.x (by simpa using hkeep.1)]
              rw [hx] at h ⊢
              exact hs' _ h (by simpa [Counted.nums, ByValue.nums] using hlt)
                (by rw [← hx]; exact hkeep.1)
            · exact o'.fact hp (by simpa using hkeep.1)
                (fun _ => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                             exact ⟨hkeep.1, hx⟩) (hF f hf)
          · have hc' : f.claim = .list := by
              cases h : f.claim with
              | sole => exact absurd h hc
              | list => rfl
            exact o'.fact hp (hl hc') (fun h => absurd h hc) (hF f hf)
        · simp only [Stmt.makes, Bool.and_eq_true, decide_eq_true_eq] at hf
          obtain ⟨⟨⟨hc, hx⟩, hp⟩, _⟩ := hf
          simp only [Fact.Holds, hc, hx, hp, Counted.nums, List.map_nil, hd]
          exact halone

/-- What `Stmt.makes` says of a write. -/
theorem written_of_made {ds ss : List Var} {keep : Prop} {x : Var} {path : List Atom} {f : Fact}
    (hc : f.claim = .sole) (hx : f.x = x) (hp : f.path = path.take f.path.length)
    (hv : ∀ y ∈ pathVars f.path, y ∉ ds ++ [x])
    (hlen : f.path.length < path.length ∨ keep ∧ f.path.length ≤ path.length) :
    Written s v ds ss keep x path f := ⟨hv, .inr ⟨hc, hx, hp, hlen⟩⟩

/-- `x[path] = a`. -/
theorem store_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (x : Var) (q : List Atom)
    (a : Opd) (chk : Check) (skip : Nat) (ha : (Stmt.store x q a chk skip).allowed F = true) :
    Steps (Known F (.store x q a chk skip)) ex s (Counted.step (.store x q a chk skip) s)
      (ByValue.step (.store x q a chk skip) v) := by
  obtain ⟨r₁, o₁⟩ := r.operand a
  refine (write_agrees (chk := chk) r r₁ o₁ (storeLeaf_ok _ _) (fun _ _ _ _ _ _ _ => rfl)
    ?_).mono fun f hf => ?_
  · simp only [Stmt.allowed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.imp id fun h => ⟨fun h' => h.1 (a.taken_touched _ h'), h.1, hF _ h.2⟩
  · rcases hf with ⟨hf, hk⟩ | hf
    · obtain ⟨hp, hk, hl⟩ := ((Stmt.store x q a chk skip).keeps_iff f).1 hk
      simp only [Stmt.keepsSole, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
      refine ⟨hp, .inl ⟨hF f hf, ?_, fun hc => (hk hc).1, fun hx => ?_⟩⟩
      · cases hc : f.claim with
        | sole => exact fun h => (hk hc).1 (a.taken_touched _ h)
        | list => exact fun h => hl hc (List.mem_append_left _ h)
      · cases hc : f.claim with
        | sole => exact ⟨rfl, .inr ((hk hc).2.resolve_left fun h => h hx)⟩
        | list => exact absurd (by simp [Stmt.defs, hx]) (hl hc)
    · simp only [Stmt.makes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
      obtain ⟨⟨⟨⟨hc, hx⟩, hlen⟩, hp⟩, hv⟩ := hf
      exact written_of_made hc hx hp hv (.inl hlen)

/-- `x[path].push(a)`. -/
theorem push_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (x : Var) (q : List Atom)
    (a : Opd) (chk : Check) (skip : Nat) (ha : (Stmt.push x q a chk skip).allowed F = true) :
    Steps (Known F (.push x q a chk skip)) ex s (Counted.step (.push x q a chk skip) s)
      (ByValue.step (.push x q a chk skip) v) := by
  obtain ⟨r₁, o₁⟩ := r.operand a
  refine (write_agrees (chk := chk) r r₁ o₁ (pushLeaf_ok _ _) (pushLeaf_skip _) ?_).mono
    fun f hf => ?_
  · simp only [Stmt.allowed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.imp id fun h => ⟨fun h' => h.1 (a.taken_touched _ h'), h.1, hF _ h.2⟩
  · rcases hf with ⟨hf, hk⟩ | hf
    · obtain ⟨hp, hk, hl⟩ := ((Stmt.push x q a chk skip).keeps_iff f).1 hk
      simp only [Stmt.keepsSole, decide_eq_true_eq] at hk
      refine ⟨hp, .inl ⟨hF f hf, ?_, fun hc => hk hc, fun hx => ?_⟩⟩
      · cases hc : f.claim with
        | sole => exact fun h => hk hc (a.taken_touched _ h)
        | list => exact fun h => hl hc (List.mem_append_left _ h)
      · cases hc : f.claim with
        | sole => exact ⟨rfl, .inl trivial⟩
        | list => exact absurd (by simp [Stmt.defs, hx]) (hl hc)
    · simp only [Stmt.makes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
      obtain ⟨⟨⟨⟨hc, hx⟩, hlen⟩, hp⟩, hv⟩ := hf
      exact written_of_made hc hx hp hv (.inr ⟨trivial, hlen⟩)

/-- The test alone. -/
theorem unique_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (x : Var)
    (q : List Atom) : Steps (Known F (.unique x q)) ex s (Counted.step (.unique x q) s)
      (ByValue.step (.unique x q) v) := by
  refine (write_agrees (chk := .proved) r r (.refl ex s v) uniqueLeaf_ok
    (fun _ _ _ _ _ _ _ => rfl) (.inl rfl)).mono fun f hf => ?_
  rcases hf with ⟨hf, hk⟩ | hf
  · obtain ⟨hp, _, hl⟩ := ((Stmt.unique x q).keeps_iff f).1 hk
    refine ⟨hp, .inl ⟨hF f hf, by simp, by simp, fun hx => ?_⟩⟩
    cases hc : f.claim with
    | sole => exact ⟨rfl, .inl trivial⟩
    | list => exact absurd (by simp [Stmt.defs, hx]) (hl hc)
  · simp only [Stmt.makes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
    obtain ⟨⟨⟨⟨hc, hx⟩, hlen⟩, hp⟩, hv⟩ := hf
    exact written_of_made hc hx hp hv (.inr ⟨trivial, hlen⟩)

/-- `d` takes the next number of the input. -/
theorem input_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (d : Var) :
    Steps (Known F (.input d)) ex s (Counted.step (.input d) s) (ByValue.step (.input d) v) := by
  obtain ⟨s', hs, r', hk, hf⟩ := number_agrees r hF (st := .input d) rfl (fun _ _ => rfl)
    (fun _ => rfl) (v.world.input.headD 0)
  cases Except.ok.inj hs
  exact ⟨{ Counted.set s d (.num (v.world.input.headD 0)) with
      world := { v.world with input := v.world.input.tail } },
    by simp only [Counted.step, r.world], ⟨r'.size, r'.good, rfl⟩, hk, hf⟩

/-- **A statement agrees**: it stops as it does over values, or its state agrees again and every
fact that it keeps or makes is true. -/
theorem step_agrees (r : Rel [] s v ex) (hF : ∀ f ∈ F, f.Holds s v) (st : Stmt)
    (ha : st.allowed F = true) :
    Steps (Known F st) ex s (Counted.step st s) (ByValue.step st v) := by
  cases st with
  | set d a => exact assign_agrees r hF d a
  | new d => exact new_agrees r hF d
  | get d y q chk => exact get_agrees r hF d y q chk
  | refill d y q chk => exact refill_agrees r hF d y q chk ha
  | store x q a chk skip => exact store_agrees r hF x q a chk skip ha
  | push x q a chk skip => exact push_agrees r hF x q a chk skip ha
  | unique x q => exact unique_agrees r hF x q
  | input d => exact input_agrees r hF d
  | panic loc => rfl
  | print a =>
    refine ⟨_, rfl, ⟨r.size, r.good, by rw [r.world, r.eval_eq]⟩, .refl _ _, fun f hf => ?_⟩
    rcases hf with ⟨hf, _⟩ | hf
    · exact hF f hf
    · simp [Stmt.makes] at hf
  | prim d p args chk =>
    simp only [Counted.step, ByValue.step, r.nums_eq args]
    cases p.eval (ByValue.nums v args) with
    | error k => rfl
    | ok n => exact number_agrees r hF rfl (fun _ _ => rfl) (fun _ => rfl) n
  | len d y q chk =>
    have := look_agrees chk (ByValue.nums v q) (r.reads y)
    simp only [Counted.step, ByValue.step, r.nums_eq q]
    cases hv : Val.look chk (ByValue.nums v q) (look v.vars y) with
    | error e => rw [hv] at this; simp only [this]; rfl
    | ok u =>
      rw [hv] at this
      obtain ⟨e, he, hr, _⟩ := this
      simp only [he, hr.items_eq.1]
      exact number_agrees r hF rfl (fun _ _ => rfl) (fun _ => rfl) _
  | extent d y =>
    simp only [Counted.step, ByValue.step, (r.reads y).items_eq.1]
    split
    · exact number_agrees r hF rfl (fun _ _ => rfl) (fun _ => rfl) _
    · rfl
  | read d y q chk =>
    have := look_agrees chk (ByValue.nums v q) (r.reads y)
    simp only [Counted.step, ByValue.step, r.nums_eq q]
    cases hv : Val.look chk (ByValue.nums v q) (look v.vars y) with
    | error e => rw [hv] at this; simp only [this]; rfl
    | ok u =>
      rw [hv] at this
      obtain ⟨e, he, hr, _⟩ := this
      simp only [he, hr.toNum_eq]
      exact number_agrees r hF rfl (fun _ _ => rfl) (fun _ => rfl) _

end Builds

end Stilt
