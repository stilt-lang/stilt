import Stilt.Counts.Headers.Writes

/-!
# Each statement does the same

`exec_known`: a statement does what it does in a build that keeps no header, whatever this one
knows, and what it knows after it is right.
-/

namespace Stilt

namespace Counts

namespace Headers

variable {B : Build} {m m' : Mem} {h h' : Vars} {k : Known} {i : Move}

/-- A longer list in the place of the one at `a`: the headers of the places that hold another are
still right, and those of registers, which may hold this one, are forgotten. -/
theorem Right.grow (r : Right B k m h) {a : Nat} {xs : List Datum} {w : Datum}
    (hxs : m.lists[a]? = some xs) (hw : Plain m w) (hk : ∀ y, Key.reg y ∉ k.held)
    (hp : ∀ p, Key.place p ∈ k.held → m.places p ≠ .list a) :
    Right B k { m with lists := m.lists.set a (xs ++ [w]) } h where
  leads := r.leads
  regs y b hy := by simpa using r.regs y b hy
  places p := (r.places p).mono (by simp)
  items b ys hys v hv := by
    refine Plain.mono (m := m) (by simp) ?_
    have ha := (List.getElem?_eq_some_iff.1 hxs).1
    by_cases hb : a = b
    · subst hb
      simp only [List.getElem?_set_self ha, Option.some.injEq] at hys
      subst hys
      rcases List.mem_append.1 hv with hv | hv
      · exact r.items a xs hxs v hv
      · rw [List.mem_singleton.1 hv]; exact hw
    · simp only [List.getElem?_set_ne hb] at hys
      exact r.items b ys hys v hv
  place p hm := by
    have := r.place p hm
    cases hv : m.places p with
    | list b =>
      have hb : a ≠ b := fun he => hp p hm (he ▸ hv)
      rw [hv] at this
      simpa [Mem.header, List.getElem?_set_ne hb] using this
    | num n => rw [hv] at this; cases this
    | ptr l => rw [hv] at this; cases this
  reg y hm := absurd hm (hk y)
  copies := r.copies

/-- The variables given the header of the list that a register holds. -/
theorem Right.holdKey (r : Right B k m h) (y : Nat) {hd : Nat × Nat}
    (hk : m.header (m.regs y) = some hd) : Right B (k.hold (k.key y)) m (put h (k.key y) hd) := by
  cases hl : k.copies.lookup y with
  | none =>
    rw [show k.key y = .reg y by simp [Known.key, hl]]
    exact r.hold hk
  | some p =>
    rw [show k.key y = .place p by simp [Known.key, hl]]
    refine r.hold (key := .place p) ?_
    show m.header (m.places p) = some hd
    rw [← r.copies y p (mem_of_lookup hl)]; exact hk

/-- A word that a register holds, for memory. -/
theorem word_plain (r : Right B k m h) {y : Nat} {v : Datum} (hv : m.word y = some v) :
    Plain m v := by
  unfold Mem.word at hv
  split at hv
  · cases hv
  · rename_i hn
    cases hv
    cases hr : m.regs y with
    | num n => trivial
    | list a => exact r.regs y a hr
    | ptr l => exact absurd hr (hn l)

/-- What is known once a list was written through `x`, whose header is `hd` from then on. -/
theorem Right.written {x : Nat}
    (r : Right B (k.forgetPlaces fun q => (B.org x).has B.first (.place q)) m h) {l : Loc}
    {hd : Nat × Nat} (hx : m.regs x = .ptr l)
    (hh : ∀ p, l = .place p → m.header (m.places p) = some hd) :
    Right B (k.written B.first (B.org x)) m (B.keep h x hd) := r.keep hx hh

/-- **Each statement does the same**, whatever the build knows, and what it knows next is right. -/
theorem exec_known (hB : B.Sound) (r : Right B k m h) (h₀ : Vars) (hf : B.org.Fits B.first i) :
    (B.exec k i m h).map (·.1) = (B.exec {} i m h₀).map (·.1) ∧
      ∀ m' h', B.exec k i m h = some (m', h') → Right B (k.after B.first B.org i) m' h' := by
  have set : ∀ {d v m' h'}, some (m.setReg d v, h) = some (m', h') →
      (∀ l, v = .ptr l → (B.org d).has B.first l = true) →
      (∀ a, v = .list a → a < m.lists.length) → Right B (k.forget d) m' h' := by
    intro d v m' h' he hv ha
    cases he; exact r.setReg d hv ha
  cases i with
  | num d n => exact ⟨rfl, fun m' h' he => set he (by simp) (by simp)⟩
  | add d y z =>
    simp only [Build.exec]
    cases m.number y with
    | none => exact ⟨rfl, by simp⟩
    | some a =>
      cases m.number z with
      | none => exact ⟨rfl, by simp⟩
      | some b => exact ⟨rfl, fun m' h' he => set he (by simp) (by simp)⟩
  | copy d y =>
    exact ⟨rfl, fun m' h' he => set he (fun l hl => Origin.le_has hf (r.leads y l hl))
      (r.regs y)⟩
  | addr d p =>
    refine ⟨rfl, fun m' h' he => set he (fun l hl => ?_) (by simp)⟩
    cases hl
    exact Origin.le_has hf (by simp [Origin.has])
  | field d x n =>
    simp only [Build.exec]
    cases hx : m.ptr x with
    | none => exact ⟨rfl, by simp⟩
    | some l =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hl : B.past l n with
      | none => exact ⟨rfl, by simp⟩
      | some l' =>
        refine ⟨rfl, fun m' h' he => set he (fun l'' he => ?_) (by simp)⟩
        cases he
        exact Origin.le_has hf (Build.past_has (r.leads x l (ptr_eq hx)) hl).1
  | index d x y =>
    simp only [Build.exec]
    cases hx : m.ptr x with
    | none => exact ⟨rfl, by simp⟩
    | some l =>
      cases m.number y with
      | none => exact ⟨rfl, by simp⟩
      | some n =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases hl : B.past l n with
        | none => exact ⟨rfl, by simp⟩
        | some l' =>
          refine ⟨rfl, fun m' h' he => set he (fun l'' he => ?_) (by simp)⟩
          cases he
          exact Origin.le_has hf (Build.past_has (r.leads x l (ptr_eq hx)) hl).2
  | load d x =>
    simp only [Build.exec]
    cases hx : m.ptr x with
    | none => exact ⟨rfl, by simp⟩
    | some l =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hv : m.read l with
      | none => exact ⟨rfl, by simp⟩
      | some v =>
        have hpl := read_plain r hv
        refine ⟨rfl, fun m' h' he => ?_⟩
        have r₁ := set he (fun l' hl => by rw [hl] at hpl; exact hpl.elim)
          fun a ha => by rw [ha] at hpl; exact hpl
        simp only [Known.after]
        cases hp : (B.org x).place? with
        | none => exact r₁
        | some p =>
          cases he
          refine { r₁ with copies := fun y q hm => ?_ }
          rcases List.mem_cons.1 hm with he | hm
          · cases he
            have := Origin.place?_has hp (r.leads x l (ptr_eq hx))
            subst this; cases hv
            simp [Mem.setReg]
          · exact r₁.copies y q hm
  | store x y =>
    simp only [Build.exec]
    cases hx : m.ptr x with
    | none => exact ⟨rfl, by simp⟩
    | some l =>
      cases hv : m.word y with
      | none => exact ⟨rfl, by simp⟩
      | some v =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases hw : m.write l v with
        | none => exact ⟨rfl, by simp⟩
        | some m₁ =>
          refine ⟨rfl, fun m' h' he => ?_⟩
          cases he
          exact (r.write (ptr_eq hx) (word_plain r hv) hw).1
  | get d y z =>
    simp only [Build.exec]
    cases m.number z with
    | none => exact ⟨rfl, by simp⟩
    | some n =>
      have h₁ := r.headerOf y
      have h₂ : Build.headerOf {} h₀ m (Known.key {} y) (m.regs y) = m.header (m.regs y) := by
        simp [Build.headerOf]
      simp only [Option.bind_eq_bind, Option.bind_some, h₁, h₂]
      cases hh : m.header (m.regs y) with
      | none => exact ⟨rfl, by simp⟩
      | some hd =>
        simp only [Option.bind_some]
        split
        · cases hv : m.read (.elem hd.1 n) with
          | none => exact ⟨rfl, by simp⟩
          | some v =>
            have hpl := read_plain r hv
            refine ⟨rfl, fun m' h' he => ?_⟩
            cases he
            exact (r.holdKey y hh).setReg d (fun l' hl => by rw [hl] at hpl; exact hpl.elim)
              fun a ha => by rw [ha] at hpl; exact hpl
        · exact ⟨rfl, by simp⟩
  | slot d x y =>
    obtain ⟨ho, hr⟩ := r.own hB h₀ x
    simp only [Build.exec]
    cases m.number y with
    | none => exact ⟨rfl, by simp⟩
    | some n =>
      simp only [Option.bind_eq_bind, Option.bind_some, ← ho]
      cases hown : B.own k m h x with
      | none => exact ⟨rfl, by simp⟩
      | some q =>
        obtain ⟨m₁, hd⟩ := q
        simp only [Option.bind_some]
        split
        · refine ⟨rfl, fun m' h' he => ?_⟩
          cases he
          obtain ⟨l, hx, hregs, hread, hh, _, r₁⟩ := hr m₁ hd hown
          refine (r₁.written (hregs ▸ hx) fun p hp => ?_).setReg d (fun l' hl => ?_) (by simp)
          · subst hp
            rw [show m₁.places p = .list hd.1 from Option.some.inj hread]; exact hh
          · cases hl; exact Origin.le_has hf rfl
        · exact ⟨rfl, by simp⟩
  | push x y =>
    have rl : Right B k.forgetRegs m h := r.less (fun _ hm => (List.mem_filter.1 hm).1) fun _ => id
    obtain ⟨ho, _⟩ := r.own hB h₀ x
    obtain ⟨hol, hr⟩ := rl.own hB h₀ x
    simp only [Build.exec]
    cases hw : m.word y with
    | none => exact ⟨rfl, by simp⟩
    | some w =>
      simp only [Option.bind_eq_bind, Option.bind_some, ho, ← hol]
      cases hown : B.own k.forgetRegs m h x with
      | none => exact ⟨rfl, by simp⟩
      | some q =>
        obtain ⟨m₁, hd⟩ := q
        obtain ⟨l, hx, hregs, hread, hh, hone, r₁⟩ := hr m₁ hd hown
        obtain ⟨xs, hxs, he⟩ := Option.map_eq_some_iff.1 hh
        simp only [Option.bind_some, hxs]
        refine ⟨rfl, fun m' h' he => ?_⟩
        cases he
        have hlen : xs.take hd.2 = xs := by rw [← he]; simp
        rw [hlen]
        have hx₁ : m₁.regs x = .ptr l := hregs ▸ hx
        have hw₁ : Plain m₁ w := word_plain (m := m₁) r₁ (y := y) (by
          unfold Mem.word at hw ⊢; rw [hregs]; exact hw)
        have r₂ := r₁.grow hxs hw₁ (fun y hm => by
          simp [Known.forgetPlaces, Known.forgetRegs, Key.at] at hm) fun p hm hp => by
          have hlp := hone p hp
          have hn := (Known.mem_forgetPlaces.1 hm).2
          have := r₁.leads x l hx₁
          rw [hlp, hn] at this; cases this
        refine r₂.written (l := l) hx₁ fun p hp => ?_
        subst hp
        have ha := (List.getElem?_eq_some_iff.1 hxs).1
        show Mem.header _ (m₁.places p) = _
        rw [show m₁.places p = .list hd.1 from Option.some.inj hread]
        simp only [Mem.header, List.getElem?_set_self ha, Option.map_some, List.length_append,
          List.length_cons, List.length_nil]
        rw [← he]
  | jump l => exact ⟨rfl, fun m' h' he => by cases he; exact r⟩
  | branch y l => exact ⟨rfl, fun m' h' he => by cases he; exact r⟩

end Headers

end Counts

end Stilt
