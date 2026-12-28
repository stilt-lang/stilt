import Stilt.Counts.Headers.Right

/-!
# The list that a write reaches

A write to a list goes through a pointer to the word that holds it. When something else holds the
list, a copy of it takes its place there, and the headers of the places that the pointer may lead
to are forgotten (`Right.own`).
-/

namespace Stilt

namespace Counts

namespace Headers

variable {B : Build} {m m' : Mem} {h h' : Vars} {k k' : Known}

/-- Writing a word that is no pointer, at a location that a pointer leads to. -/
theorem Right.write (r : Right B k m h) {x : Nat} {l : Loc} (hx : m.regs x = .ptr l) {v : Datum}
    (hv : Plain m v) (hw : m.write l v = some m') :
    Right B (k.forgetPlaces fun q => (B.org x).has B.first (.place q)) m' h ∧
      m'.regs = m.regs ∧ m'.read l = some v := by
  cases l with
  | place p =>
    simp only [Mem.write, Option.some.injEq] at hw
    subst hw
    refine ⟨r.wrote hx rfl (fun q hq => put_ne _ _ fun he => hq (he ▸ rfl)) (fun q => ?_)
      r.items fun a xs hxs => ⟨xs, hxs, rfl⟩, rfl, by simp [Mem.read]⟩
    by_cases hq : q = p
    · subst hq; simp only [put_same]; exact hv.mono (Nat.le_refl _)
    · simp only [put_ne _ _ hq]; exact (r.places q).mono (Nat.le_refl _)
  | elem a i =>
    cases hxs : m.lists[a]? with
    | none => simp [Mem.write, hxs] at hw
    | some xs =>
      simp only [Mem.write, hxs, Option.bind_eq_bind, Option.bind_some] at hw
      split at hw
      · rename_i hi
        cases hw
        have ha := (List.getElem?_eq_some_iff.1 hxs).1
        have pl : ∀ w, Plain m w → Plain { m with lists := m.lists.set a (xs.set i v) } w :=
          fun w hw => hw.mono (by simp)
        refine ⟨r.wrote hx rfl (fun _ _ => rfl) (fun q => pl _ (r.places q))
          (fun b ys hys w hw => ?_)
          fun b ys hys => ?_, rfl, by simp [Mem.read, ha, hi]⟩
        · by_cases hb : a = b
          · subst hb
            simp only [List.getElem?_set_self ha, Option.some.injEq] at hys
            subst hys
            rcases List.mem_or_eq_of_mem_set hw with hw | rfl
            · exact pl _ (r.items a xs hxs w hw)
            · exact pl _ hv
          · simp only [List.getElem?_set_ne hb] at hys
            exact pl _ (r.items b ys hys w hw)
        · by_cases hb : a = b
          · subst hb
            rw [hxs] at hys; cases hys
            exact ⟨xs.set i v, by simp [ha], by simp⟩
          · exact ⟨ys, by simp [List.getElem?_set_ne hb, hys], rfl⟩
      · cases hw

/-- The variables, given the header of the list that is where `x` leads. -/
theorem Right.keep (r : Right B k m h) {x : Nat} {l : Loc} {hd : Nat × Nat}
    (hx : m.regs x = .ptr l) (hh : ∀ p, l = .place p → m.header (m.places p) = some hd) :
    Right B (match (B.org x).place? with | some p => k.hold (.place p) | none => k) m
      (B.keep h x hd) := by
  unfold Build.keep
  cases hp : (B.org x).place? with
  | none => exact r
  | some p => exact r.hold (key := .place p) (hh p (Origin.place?_has hp (r.leads x l hx)))

theorem ptr_eq {x : Nat} {l : Loc} (h : m.ptr x = some l) : m.regs x = .ptr l := by
  unfold Mem.ptr at h; split at h <;> simp_all

theorem read_plain (r : Right B k m h) {l : Loc} {v : Datum} (hv : m.read l = some v) :
    Plain m v := by
  cases l with
  | place p => cases hv; exact r.places p
  | elem a i =>
    obtain ⟨xs, hxs, hi⟩ := Option.bind_eq_some_iff.1 hv
    exact r.items a xs hxs v (List.mem_of_getElem? hi)

/-- A list more, which nothing holds yet. -/
theorem Right.more (r : Right B k m h) {xs : List Datum} (hx : ∀ v ∈ xs, Plain m v) :
    Right B k { m with lists := m.lists ++ [xs] } h := by
  have pl : ∀ w, Plain m w → Plain { m with lists := m.lists ++ [xs] } w :=
    fun w hw => hw.mono (by simp)
  have hh : ∀ v hd, m.header v = some hd →
      Mem.header { m with lists := m.lists ++ [xs] } v = some hd := by
    intro v hd hv
    cases v with
    | list a =>
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 hv
      simp [Mem.header, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hys).1, hys]
    | num n => cases hv
    | ptr l => cases hv
  exact {
    leads := r.leads
    regs := fun y a hy => by
      have := r.regs y a hy; simp only [List.length_append]; omega
    places := fun p => pl _ (r.places p)
    items := fun a ys hys v hv => by
      by_cases ha : a < m.lists.length
      · rw [List.getElem?_append_left ha] at hys; exact pl _ (r.items a ys hys v hv)
      · rw [List.getElem?_append_right (by omega)] at hys
        exact pl _ (hx v (by
          rw [List.mem_singleton.1 (List.mem_of_getElem? hys)] at hv; exact hv))
    place := fun p hm => hh _ _ (r.place p hm)
    reg := fun y hm => hh _ _ (r.reg y hm)
    copies := r.copies }

/-- **The list that a pointer leads to, for a write**: the header is the one in memory, whether
the variables gave it or not; no other place holds the list; and the headers of the places that the
pointer may lead to are forgotten. -/
theorem Right.own (hB : B.Sound) (r : Right B k m h) (h₀ : Vars) (x : Nat) :
    B.own k m h x = B.own {} m h₀ x ∧ ∀ m' hd, B.own k m h x = some (m', hd) →
      ∃ l, m.regs x = .ptr l ∧ m'.regs = m.regs ∧ m'.read l = some (.list hd.1) ∧
        m'.header (.list hd.1) = some hd ∧ (∀ p, m'.places p = .list hd.1 → l = .place p) ∧
        Right B (k.forgetPlaces fun q => (B.org x).has B.first (.place q)) m' h := by
  unfold Build.own
  cases hx : m.ptr x with
  | none => exact ⟨rfl, by simp⟩
  | some l =>
    have hl := ptr_eq hx
    have lists : ∀ (m : Mem) v hd, m.header v = some hd → v = .list hd.1 := by
      intro m v hd hv
      cases v with
      | list a => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hv; rfl
      | _ => cases hv
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i ht
      cases hv : m.read l with
      | none => exact ⟨rfl, by simp⟩
      | some v =>
        have hat : B.headerAt k h m x v = m.header v := by
          unfold Build.headerAt
          cases hp : (B.org x).place? with
          | none => rfl
          | some p =>
            have he := Origin.place?_has hp (r.leads x l hl)
            subst he; cases hv
            simp only [Build.headerOf]
            split
            · rename_i hm; exact (r.place p hm).symm
            · rfl
        have hat₀ : B.headerAt {} h₀ m x v = m.header v := by
          unfold Build.headerAt
          cases (B.org x).place? <;> simp [Build.headerOf]
        simp only [Option.bind_some, hat, hat₀, true_and]
        intro m' hd h₁
        obtain ⟨hd', hh, he⟩ := Option.bind_eq_some_iff.1 h₁
        cases he
        have hve := lists m v hd hh
        subst hve
        exact ⟨l, hl, rfl, hv, hh, fun p hp => hB m l hd.1 p ht hv hp,
          r.less (fun _ hm => (List.mem_filter.1 hm).1) fun _ hm => (List.mem_filter.1 hm).1⟩
    · refine ⟨rfl, fun m' hd h₁ => ?_⟩
      obtain ⟨m₁, hc, h₁⟩ := Option.bind_eq_some_iff.1 h₁
      obtain ⟨v, hv, h₁⟩ := Option.bind_eq_some_iff.1 h₁
      obtain ⟨hd', hh, he⟩ := Option.bind_eq_some_iff.1 h₁
      cases he
      unfold Mem.copyAt at hc
      split at hc
      · rename_i a ha
        split at hc
        · rename_i xs hxs
          have r₁ := r.more (r.items a xs hxs)
          obtain ⟨r₂, hr₂, hread⟩ := r₁.write (x := x) hl
            (by simp only [Plain, List.length_append, List.length_cons]; omega) hc
          have hve := hread.symm.trans hv
          cases hve
          have := lists _ _ _ hh
          injection this with this
          rw [← this]
          refine ⟨l, hl, hr₂, hread, by rw [← hh], fun p hp => ?_, r₂⟩
          cases l with
          | place q =>
            simp only [Mem.write, Option.some.injEq] at hc
            subst hc
            by_cases hq : p = q
            · rw [hq]
            · have hpl := r.places p
              simp only [put_ne _ _ hq] at hp
              rw [hp] at hpl; simp only [Plain] at hpl; omega
          | elem b i =>
            obtain ⟨ys, _, hc⟩ := Option.bind_eq_some_iff.1 hc
            split at hc
            · cases hc
              have hpl := r.places p
              simp only at hp
              rw [hp] at hpl; simp only [Plain] at hpl; omega
            · cases hc
        · cases hc
      · cases hc

end Headers

end Counts

end Stilt
