import Stilt.Staging.Templates

/-!
# The bindings of a match

`Binds b ρ` says that bindings `ρ` have what a pattern's paths `b` promise: a form for a
fragment outside every repetition, and, for the fragments of one repetition, as many rounds
each, whose bindings have in turn what the repetition's contents promise. A match of a pattern
that keeps the rules of macros.pattern-checks gives such bindings (`bindAll_binds`).
-/

namespace Stilt.Staging

section

variable (G : Grammar)

/-- Bindings have what paths promise; `inner` gives the rounds of each repetition. -/
inductive Binds : (String → Option Path) → Bindings → Prop
  | mk {b : String → Option Path} {ρ : Bindings} (inner : List String → List Bindings) :
      (∀ x, b x = none → ρ x = none) →
      (∀ x, b x = some [] → ∃ k ts, ρ x = some (.form k ts) ∧ G.accepts k ts = true) →
      (∀ x id p, b x = some (id :: p) → ρ x = some (.rounds ((inner id).filterMap (· x))) ∧
        ∀ e ∈ inner id, (e x).isSome = true) →
      (∀ id, ∀ e ∈ inner id, Binds (within b id) e) → Binds b ρ

end

variable {G : Grammar}

theorem Binds.isSome {b : String → Option Path} {ρ : Bindings} (h : Binds G b ρ) {x : String}
    (hx : (b x).isSome = true) : (ρ x).isSome = true := by
  obtain ⟨inner, _, hform, hrounds, _⟩ := h
  cases hb : b x with
  | none => simp [hb] at hx
  | some p =>
    cases p with
    | nil => obtain ⟨_, _, h, _⟩ := hform x hb; simp [h]
    | cons id p => simp [(hrounds x id p hb).1]

mutual

/-- A pattern says where it binds the fragments it names, and no other. -/
theorem Matcher.paths_isSome : ∀ (m : Matcher) (x : String),
    (m.paths x).isSome = true ↔ x ∈ m.names
  | .tok _, x => by simp [Matcher.paths, Matcher.names]
  | .group _ ms, x => by simpa [Matcher.paths, Matcher.names] using pathsAll_isSome ms x
  | .frag y _, x => by simp [Matcher.paths, Matcher.names]
  | .rep ms _ _, x => by simpa [Matcher.paths, Matcher.names] using pathsAll_isSome ms x

theorem pathsAll_isSome : ∀ (ms : List Matcher) (x : String),
    (pathsAll ms x).isSome = true ↔ x ∈ namesAll ms
  | [], x => by simp [pathsAll, namesAll]
  | m :: ms, x => by
    simp [pathsAll, namesAll, Matcher.paths_isSome m x, pathsAll_isSome ms x]

end

mutual

/-- The outermost repetition that binds a fragment holds it, and holds only fragments of its
pattern. -/
theorem Matcher.paths_id : ∀ (m : Matcher) {x : String} {id : List String} {p : Path},
    m.paths x = some (id :: p) → x ∈ id ∧ ∀ y ∈ id, y ∈ m.names
  | .tok _, _, _, _, h => by simp [Matcher.paths] at h
  | .group _ ms, _, _, _, h => pathsAll_id ms h
  | .frag y _, _, _, _, h => by simp [Matcher.paths] at h
  | .rep ms _ _, x, id, p, h => by
    simp only [Matcher.paths, Option.map_eq_some_iff, List.cons.injEq] at h
    obtain ⟨q, hq, rfl, rfl⟩ := h
    exact ⟨(pathsAll_isSome ms x).1 (by simp [hq]), fun y hy => hy⟩

theorem pathsAll_id : ∀ (ms : List Matcher) {x : String} {id : List String} {p : Path},
    pathsAll ms x = some (id :: p) → x ∈ id ∧ ∀ y ∈ id, y ∈ namesAll ms
  | [], _, _, _, h => by simp [pathsAll] at h
  | m :: ms, x, id, p, h => by
    simp only [pathsAll, Option.or_eq_some_iff] at h
    simp only [namesAll, List.mem_append]
    rcases h with h | ⟨_, h⟩
    · exact ⟨(Matcher.paths_id m h).1, fun y hy => .inl ((Matcher.paths_id m h).2 y hy)⟩
    · exact ⟨(pathsAll_id ms h).1, fun y hy => .inr ((pathsAll_id ms h).2 y hy)⟩

end

theorem within_or_left {b₁ b₂ : String → Option Path} {id : List String}
    (h : ∀ x p, b₂ x ≠ some (id :: p)) :
    within (fun x => (b₁ x).or (b₂ x)) id = within b₁ id := by
  funext x
  simp only [within]
  cases h₁ : b₁ x with
  | some p => simp
  | none =>
    cases h₂ : b₂ x with
    | none => simp
    | some p =>
      cases p with
      | nil => simp
      | cons id' p => simp [show id' ≠ id from fun he => h x p (he ▸ h₂)]

theorem within_or_right {b₁ b₂ : String → Option Path} {id : List String}
    (h : ∀ x p, b₁ x ≠ some (id :: p)) (hd : ∀ x, (b₁ x).isSome = true → b₂ x = none) :
    within (fun x => (b₁ x).or (b₂ x)) id = within b₂ id := by
  funext x
  simp only [within]
  cases h₁ : b₁ x with
  | none => simp
  | some p =>
    rw [hd x (by simp [h₁])]
    cases p with
    | nil => simp
    | cons id' p => simp [show id' ≠ id from fun he => h x p (he ▸ h₁)]

/-- The bindings of two parts of a pattern that share no fragment, together. -/
theorem Binds.or {b₁ b₂ : String → Option Path} {ρ₁ ρ₂ : Bindings} (h₁ : Binds G b₁ ρ₁)
    (h₂ : Binds G b₂ ρ₂) (hd : ∀ x, (b₁ x).isSome = true → b₂ x = none)
    (hid : ∀ id x p y q, b₁ x = some (id :: p) → b₂ y ≠ some (id :: q)) :
    Binds G (fun x => (b₁ x).or (b₂ x)) (fun x => (ρ₁ x).or (ρ₂ x)) := by
  obtain ⟨inner₁, none₁, form₁, rounds₁, fits₁⟩ := h₁
  obtain ⟨inner₂, none₂, form₂, rounds₂, fits₂⟩ := h₂
  classical
  refine .mk (fun id => if ∃ x p, b₁ x = some (id :: p) then inner₁ id else inner₂ id)
    (fun x h => ?_) (fun x h => ?_) (fun x id p h => ?_) fun id e he => ?_
  · obtain ⟨h₁, h₂⟩ := Option.or_eq_none_iff.1 h
    simp [none₁ x h₁, none₂ x h₂]
  · rcases Option.or_eq_some_iff.1 h with h | ⟨h, h'⟩
    · obtain ⟨k, ts, hr, ha⟩ := form₁ x h
      exact ⟨k, ts, by simp [hr], ha⟩
    · obtain ⟨k, ts, hr, ha⟩ := form₂ x h'
      exact ⟨k, ts, by simp [none₁ x h, hr], ha⟩
  · rcases Option.or_eq_some_iff.1 h with h | ⟨h, h'⟩
    · rw [ite_eq_left ⟨x, p, h⟩, (rounds₁ x id p h).1]
      exact ⟨rfl, (rounds₁ x id p h).2⟩
    · rw [ite_eq_right fun ⟨y, q, hy⟩ => hid id y q x p hy h', none₁ x h, (rounds₂ x id p h').1]
      exact ⟨rfl, (rounds₂ x id p h').2⟩
  · split at he
    · rename_i hex
      obtain ⟨x, p, hx⟩ := hex
      rw [within_or_left fun y q => hid id x p y q hx]
      exact fits₁ id e he
    · rename_i hex
      rw [within_or_right (fun x p h => hex ⟨x, p, h⟩) hd]
      exact fits₂ id e he

theorem Binds.none : Binds G (fun _ => Option.none) (fun _ => Option.none) :=
  .mk (fun _ => []) (by simp) (by simp) (by simp) (by simp)

mutual

theorem Matcher.bind_binds : ∀ (m : Matcher) {ts : List Tree} {f : Found}, m.names.Nodup →
    Fits G m ts f → Binds G m.paths (m.bind f)
  | .tok _, _, _, _, .tok => .none
  | .group _ ms, _, _, hn, .group h => bindAll_binds ms hn h
  | .frag x k, ts, _, _, .frag h => .mk (fun _ => [])
      (fun y hy => by simp only [Matcher.paths, ite_eq_right_iff, reduceCtorEq, imp_false] at hy
                      simp [Matcher.bind, hy])
      (fun y hy => by
        simp only [Matcher.paths, Option.ite_none_right_eq_some] at hy
        exact ⟨k, ts, by simp [Matcher.bind, hy.1], h⟩)
      (fun y id p hy => by simp [Matcher.paths] at hy) (by simp)
  | .rep ms sep plus, _, _, hn, .rep (rounds := rs) h _ => by
    have hall : ∀ r ∈ rs, Binds G (pathsAll ms) (bindAll ms r) := by
      have : ∀ {ts rs}, Rounds G ms sep ts rs → ∀ r ∈ rs, ∃ ts, FitsAll G ms ts r := by
        intro ts rs h
        induction rs generalizing ts with
        | nil => simp
        | cons r rs ih =>
          intro r' hr
          rcases List.mem_cons.1 hr with rfl | hr
          · cases h with
            | last h => exact ⟨_, h⟩
            | cons h _ => exact ⟨_, h⟩
          · cases h with
            | last => cases hr
            | cons _ h => exact ih h r' hr
      intro r hr
      obtain ⟨_, hr⟩ := this h r hr
      exact bindAll_binds ms hn hr
    refine .mk (fun id => if id = namesAll ms then rs.map (bindAll ms) else []) (fun x hx => ?_)
      (fun x hx => ?_) (fun x id p hx => ?_) fun id e he => ?_
    · have : x ∉ namesAll ms := fun hm => by
        have := (pathsAll_isSome ms x).2 hm
        simp only [Matcher.paths, Option.map_eq_none_iff] at hx
        simp [hx] at this
      simp [Matcher.bind, this]
    · simp [Matcher.paths] at hx
    · simp only [Matcher.paths, Option.map_eq_some_iff, List.cons.injEq] at hx
      obtain ⟨q, hq, rfl, rfl⟩ := hx
      have hx : (pathsAll ms x).isSome = true := by simp [hq]
      refine ⟨by simp [Matcher.bind, (pathsAll_isSome ms x).1 hx, List.filterMap_map, Function.comp_def],
        fun e he => ?_⟩
      simp only [ite_true, List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact (hall r hr).isSome hx
    · split at he
      · rename_i hid
        subst hid
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
        have : within (Matcher.rep ms sep plus).paths (namesAll ms) = pathsAll ms := by
          funext x
          unfold within
          simp only [Matcher.paths]
          cases pathsAll ms x <;> simp
        rw [this]
        exact hall r hr
      · cases he

/-- A match of a pattern whose fragments have names of their own binds each of them as the
pattern says: outside every repetition to one form of its kind, and the fragments of one
repetition to as many rounds each (macros.patterns, macros.templates). -/
theorem bindAll_binds : ∀ (ms : List Matcher) {ts : List Tree} {fs : List Found},
    (namesAll ms).Nodup → FitsAll G ms ts fs → Binds G (pathsAll ms) (bindAll ms fs)
  | [], _, _, _, .nil => .none
  | m :: ms, _, _, hn, .cons h hms => by
    obtain ⟨hm, hms', hdisj⟩ := List.nodup_append.1 hn
    refine (Matcher.bind_binds m hm h).or (bindAll_binds ms hms' hms) (fun x hx => ?_)
      fun id x p y q hx hy => ?_
    · have hx := (Matcher.paths_isSome m x).1 hx
      cases hp : pathsAll ms x with
      | none => rfl
      | some p => exact absurd rfl (hdisj x hx x ((pathsAll_isSome ms x).1 (by simp [hp])))
    · -- A repetition's fragments are its own, so no two repetitions are known by the same.
      have hid := (Matcher.paths_id m hx).2 y (pathsAll_id ms hy).1
      exact hdisj y hid y ((pathsAll_isSome ms y).1 (by simp [hy])) rfl

end

end Stilt.Staging
