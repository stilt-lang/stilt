import Stilt.Staging.Bindings

/-!
# A checked template is always written

`checked_template_fills`: a template that keeps the rules of macros.templates, given the bindings
of any use that its pattern matches, is written in full. No use of a macro whose declaration is
accepted finds its template wanting, so every fault of a template is reported where the macro is
declared. The examples of `Stilt.Staging.Uses` break each rule, and their templates can't be written.
-/

namespace Stilt.Staging

mutual

/-- Whether every form that a piece holds is one form of its kind. -/
def Piece.formed (G : Grammar) : Piece → Bool
  | .tok _ => true
  | .group _ ps => allFormed G ps
  | .form k ts => G.accepts k ts

def allFormed (G : Grammar) : List Piece → Bool
  | [] => true
  | p :: ps => p.formed G && allFormed G ps

end

theorem allFormed_append (G : Grammar) (ps qs : List Piece) :
    allFormed G (ps ++ qs) = (allFormed G ps && allFormed G qs) := by
  induction ps with
  | nil => simp [allFormed]
  | cons p ps ih => simp [allFormed, ih, Bool.and_assoc]

theorem joined_formed (G : Grammar) (sep : Option Tok) : ∀ (rs : List (List Piece)),
    (∀ r ∈ rs, allFormed G r = true) → allFormed G (joined sep rs) = true
  | [], _ => rfl
  | [r], h => h r (by simp)
  | r :: r' :: rs, h => by
    have hs : allFormed G (sepPieces sep) = true := by cases sep <;> rfl
    simp only [joined, allFormed_append, Bool.and_eq_true]
    exact ⟨⟨h r (by simp), hs⟩, joined_formed G sep (r' :: rs) fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- When each has a result with a property, all have. -/
theorem allSome_of {α : Type} {P : α → Prop} : ∀ (l : List (Option α)),
    (∀ a ∈ l, ∃ x, a = some x ∧ P x) →
      ∃ xs, allSome l = some xs ∧ xs.length = l.length ∧ ∀ x ∈ xs, P x
  | [], _ => ⟨[], rfl, rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨x, rfl, hx⟩ := h a (by simp)
    obtain ⟨xs, hs, hl, hxs⟩ := allSome_of l fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨x :: xs, by simp [allSome, hs], by simp [hl], by simpa using ⟨hx, hxs⟩⟩

/-- Reading what each of a list of bindings gives a name, when each gives it something. -/
theorem filterMap_all {x : String} : ∀ (es : List Bindings), (∀ e ∈ es, (e x).isSome = true) →
    (es.filterMap (· x)).length = es.length ∧
      ∀ i : Nat, (es.filterMap (· x))[i]? = (es[i]?).bind (· x)
  | [], _ => by simp
  | e :: es, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h e (by simp))
    obtain ⟨hl, hi⟩ := filterMap_all es fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨by simp [hv, hl], fun i => ?_⟩
    cases i with
    | zero => simp [hv]
    | succ i => simpa [hv] using hi i

mutual

/-- A checked template names only fragments that its pattern binds (macros.templates). -/
theorem Templ.check_names : ∀ (t : Templ) {b : String → Option Path}, t.check b = true →
    ∀ x ∈ t.names, (b x).isSome = true
  | .tok _, _, _, x, hx => by simp [Templ.names] at hx
  | .group _ ts, _, h, x, hx => checkTemplates_names ts h x hx
  | .frag y, _, h, x, hx => by
    simp only [Templ.names, List.mem_singleton] at hx
    subst hx
    simp only [Templ.check, beq_iff_eq] at h
    simp [h]
  | .rep ts sep, b, h, x, hx => by
    obtain ⟨id, h⟩ : ∃ id, checkTemplates (within b id) ts = true := by
      simp only [Templ.check] at h
      split at h
      · cases h
      · split at h
        · exact ⟨_, h⟩
        · cases h
    have := checkTemplates_names ts h x hx
    unfold within at this
    split at this
    · rename_i hb; simp [hb]
    · cases this

theorem checkTemplates_names : ∀ (ts : List Templ) {b : String → Option Path},
    checkTemplates b ts = true → ∀ x ∈ templNames ts, (b x).isSome = true
  | [], _, _, x, hx => by simp [templNames] at hx
  | t :: ts, _, h, x, hx => by
    simp only [checkTemplates, Bool.and_eq_true] at h
    rcases List.mem_append.1 hx with hx | hx
    · exact Templ.check_names t h.1 x hx
    · exact checkTemplates_names ts h.2 x hx

end

theorem within_some {b : String → Option Path} {id : List String} {x : String}
    (h : (within b id x).isSome = true) : ∃ p, b x = some (id :: p) := by
  unfold within at h
  split at h
  · rename_i id' p hb
    split at h
    · rename_i he; exact ⟨p, he ▸ hb⟩
    · cases h
  · cases h

/-- Fragments bound in as many rounds each run a repetition that many times. -/
theorem count_eq {ρ : Bindings} {n : Nat} : ∀ {xs : List String}, xs ≠ [] →
    (∀ x ∈ xs, ∃ bs, ρ.rounds x = some bs ∧ bs.length = n) → ρ.count xs = some n
  | [], h, _ => absurd rfl h
  | [x], _, h => by obtain ⟨bs, hb, hl⟩ := h x (by simp); simp [Bindings.count, hb, hl]
  | x :: y :: xs, _, h => by
    obtain ⟨bs, hb, hl⟩ := h x (by simp)
    have := count_eq (xs := y :: xs) (by simp) fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp [Bindings.count, hb, this, hl]

variable {G : Grammar}

mutual

theorem Templ.fill_some : ∀ (t : Templ) {b : String → Option Path} {ρ ρ' : Bindings},
    t.check b = true → Binds G b ρ' → (∀ x ∈ t.names, ρ x = ρ' x) →
    ∃ ps, t.fill ρ = some ps ∧ allFormed G ps = true
  | .tok t, _, _, _, _, _, _ => ⟨[.tok t], rfl, rfl⟩
  | .group d ts, _, _, _, h, hb, he => by
    obtain ⟨ps, hp, hf⟩ := fillTempls_some ts h hb he
    exact ⟨[.group d ps], by simp [Templ.fill, hp], by simp [allFormed, Piece.formed, hf]⟩
  | .frag x, _, _, _, h, .mk _ _ hform _ _, he => by
    obtain ⟨k, ts, hr, ha⟩ := hform x (by simpa [Templ.check] using h)
    refine ⟨[.form k ts], ?_, by simp [allFormed, Piece.formed, ha]⟩
    simp [Templ.fill, he x (by simp [Templ.names]), hr]
  | .rep ts sep, b, ρ, ρ', h, hb, he => by
    obtain ⟨rounds, hr, _, hf⟩ := rep_rounds ts sep h hb he
    exact ⟨joined sep rounds, hr, joined_formed G sep rounds hf⟩

/-- A repetition of a checked template runs once for each round of the pattern's repetition that
binds the fragments it names (macros.templates). -/
theorem rep_rounds : ∀ (ts : List Templ) (sep : Option Tok) {b : String → Option Path}
    {ρ ρ' : Bindings}, (Templ.rep ts sep).check b = true → Binds G b ρ' →
    (∀ x ∈ templNames ts, ρ x = ρ' x) →
    ∃ rounds, (Templ.rep ts sep).fill ρ = some (joined sep rounds) ∧
      (∀ x ∈ templNames ts, ∃ bs, ρ x = some (.rounds bs) ∧ bs.length = rounds.length) ∧
      ∀ r ∈ rounds, allFormed G r = true
  | ts, sep, b, ρ, ρ', h, .mk inner _ _ hrounds hfits, he => by
    obtain ⟨id, hne, h⟩ : ∃ id, templNames ts ≠ [] ∧ checkTemplates (within b id) ts = true := by
      simp only [Templ.check] at h
      split at h
      · cases h
      · rename_i hn
        split at h
        · exact ⟨_, by simp [hn], h⟩
        · cases h
    -- Every fragment the repetition names is bound in the same repetition of the pattern.
    have hname : ∀ x ∈ templNames ts, ρ x = some (.rounds ((inner id).filterMap (· x))) ∧
        ∀ e ∈ inner id, (e x).isSome = true := fun x hx => by
      obtain ⟨p, hp⟩ := within_some (checkTemplates_names ts h x hx)
      rw [he x hx]
      exact hrounds x id p hp
    have hcount : ρ.count (templNames ts) = some (inner id).length := count_eq hne fun x hx =>
      ⟨_, by rw [Bindings.rounds, (hname x hx).1], (filterMap_all _ (hname x hx).2).1⟩
    obtain ⟨rounds, hs, hl, hf⟩ := allSome_of (P := fun r => allFormed G r = true)
      ((List.range (inner id).length).map fun i => fillTempls (ρ.round (templNames ts) i) ts)
      (fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        have hi : i < (inner id).length := List.mem_range.1 hi
        refine fillTempls_some ts h (hfits id (inner id)[i] (List.getElem_mem hi)) fun x hx => ?_
        obtain ⟨hr, hsome⟩ := hname x hx
        simp [Bindings.round, hx, Bindings.rounds, hr, (filterMap_all _ hsome).2 i, hi])
    refine ⟨rounds, by simp [Templ.fill, hcount, hs], fun x hx => ⟨_, (hname x hx).1, ?_⟩, hf⟩
    rw [(filterMap_all _ (hname x hx).2).1, hl]
    simp

theorem fillTempls_some : ∀ (ts : List Templ) {b : String → Option Path} {ρ ρ' : Bindings},
    checkTemplates b ts = true → Binds G b ρ' → (∀ x ∈ templNames ts, ρ x = ρ' x) →
    ∃ ps, fillTempls ρ ts = some ps ∧ allFormed G ps = true
  | [], _, _, _, _, _, _ => ⟨[], rfl, rfl⟩
  | t :: ts, _, _, _, h, hb, he => by
    simp only [checkTemplates, Bool.and_eq_true] at h
    obtain ⟨ps, hp, hpf⟩ := Templ.fill_some t h.1 hb fun x hx => he x (List.mem_append_left _ hx)
    obtain ⟨qs, hq, hqf⟩ := fillTempls_some ts h.2 hb fun x hx => he x (List.mem_append_right _ hx)
    exact ⟨ps ++ qs, by simp [fillTempls, hp, hq], by simp [allFormed_append, hpf, hqf]⟩

end

/-- **A checked template is always written.** For a pattern that names each fragment once and a
template that keeps the rules of macros.templates, every use that matches has an expansion, and
each fragment stands in it as one form of its kind (macros.expansion). -/
theorem checked_template_fills {ms : List Matcher} {ts : List Templ} (hd : distinct ms = true)
    (hc : checkTemplate ms ts = true) {use : List Tree} {fs : List Found}
    (hf : FitsAll G ms use fs) :
    ∃ ps, fillTempls (bindAll ms fs) ts = some ps ∧ allFormed G ps = true :=
  fillTempls_some ts hc (bindAll_binds ms (by simpa [distinct] using hd) hf) fun _ _ => rfl

end Stilt.Staging
