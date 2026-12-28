import Stilt.Library.Regex.Language
import Stilt.Library.Regex.Compiled

/-!
# Whether a pattern matches

`search_isSome`: for every pattern, with repeated parts that may match nothing too, `search`
gives a match exactly when the text has a part that the pattern matches, from its start on.
`is_match` and whether `find` gives `none` follow from it (std.regex-matching).
-/

namespace Stilt.Library.Regex

variable {P : List Op} {points : List Nat}

variable (P points) in
/-- Some way leads from the instruction, at the position, to the end of a match. -/
def Finishes (pc i : Nat) : Prop := ∃ n, Ends P points n pc i

/-- The instruction has the mark of the position, or it isn't one of the program. -/
def Marked (M : Marks) (i pc : Nat) : Prop := M[pc]? = some (some i) ∨ M.length ≤ pc

variable (P points) in
/-- What an instruction with a mark leads to has a mark too, or is in the list. -/
def Followed (L : List Thread) (M : Marks) (i pc : Nat) : Prop :=
  match P[pc]? with
  | some (.jump to) => Marked M i to
  | some (.split a b) => Marked M i a ∧ Marked M i b
  | some (.save _) => Marked M i (pc + 1)
  | some (.assert w) => holds w points i = true → Marked M i (pc + 1)
  | _ => ∃ t ∈ L, t.pc = pc

/-- `L'` and `M'` have the threads and the marks of `L` and `M`. -/
structure Grown (i : Nat) (L : List Thread) (M : Marks) (L' : List Thread) (M' : Marks) : Prop where
  threads : ∀ t ∈ L, t ∈ L'
  marks : ∀ v : Nat, M[v]? = some (some i) → M'[v]? = some (some i)
  length : M'.length = M.length

theorem Grown.trans {i : Nat} {L L' L'' : List Thread} {M M' M'' : Marks}
    (h : Grown i L M L' M') (h' : Grown i L' M' L'' M'') : Grown i L M L'' M'' :=
  ⟨fun t ht => h'.threads t (h.threads t ht), fun v hv => h'.marks v (h.marks v hv),
    h'.length.trans h.length⟩

theorem Grown.marked {i pc : Nat} {L L' : List Thread} {M M' : Marks} (h : Grown i L M L' M')
    (hm : Marked M i pc) : Marked M' i pc :=
  hm.imp (h.marks pc) fun hl => by rw [h.length]; exact hl

theorem Grown.followed {i pc : Nat} {L L' : List Thread} {M M' : Marks} (h : Grown i L M L' M')
    (hf : Followed P points L M i pc) : Followed P points L' M' i pc := by
  unfold Followed at hf ⊢
  split at hf
  · exact h.marked hf
  · exact ⟨h.marked hf.1, h.marked hf.2⟩
  · exact h.marked hf
  · exact fun hw => h.marked (hf hw)
  · obtain ⟨t, ht, he⟩ := hf
    exact ⟨t, h.threads t ht, he⟩

/-- Marks that are followed lead to a thread that leads to a match, when they do. -/
theorem leads_thread {L : List Thread} {M : Marks} {i : Nat} (hl : M.length = P.length)
    (hf : ∀ v, M[v]? = some (some i) → Followed P points L M i v) {pc : Nat}
    (hm : Marked M i pc) (h : Finishes P points pc i) : ∃ t ∈ L, Finishes P points t.pc i := by
  obtain ⟨n, h⟩ := h
  have hin : ∀ {n pc}, Ends P points n pc i → pc < P.length := by
    intro n pc h
    have : ∃ op, P[pc]? = some op := by cases h <;> exact ⟨_, ‹P[pc]? = some _›⟩
    obtain ⟨op, h⟩ := this
    exact (List.getElem?_eq_some_iff.1 h).1
  induction n generalizing pc with
  | zero =>
    have hf := hf pc (hm.resolve_right (by have := hin h; omega))
    unfold Followed at hf
    have hx := h
    cases h with
    | done h1 =>
      rw [h1] at hf
      obtain ⟨t, ht, rfl⟩ := hf
      exact ⟨t, ht, _, hx⟩
  | succ n ih =>
    have hf := hf pc (hm.resolve_right (by have := hin h; omega))
    unfold Followed at hf
    have hx := h
    cases h with
    | cls h1 h2 h3 =>
      rw [h1] at hf
      obtain ⟨t, ht, rfl⟩ := hf
      exact ⟨t, ht, _, hx⟩
    | jump h1 h2 => rw [h1] at hf; exact ih hf h2
    | first h1 h2 => rw [h1] at hf; exact ih hf.1 h2
    | second h1 h2 => rw [h1] at hf; exact ih hf.2 h2
    | save h1 h2 => rw [h1] at hf; exact ih hf h2
    | assert h1 h2 h3 => rw [h1] at hf; exact ih (hf h2) h3

/-- An instruction at which a thread of a list waits. -/
theorem waits_or {pc : Nat} (h : pc < P.length) (h1 : ∀ to, P[pc]? ≠ some (.jump to))
    (h2 : ∀ a b, P[pc]? ≠ some (.split a b)) (h3 : ∀ k, P[pc]? ≠ some (.save k))
    (h4 : ∀ w, P[pc]? ≠ some (.assert w)) : Waits P pc := by
  have he : P[pc]? = some P[pc] := List.getElem?_eq_getElem h
  cases hp : P[pc] with
  | done => exact .inl (by rw [he, hp])
  | cls rs => exact .inr ⟨rs, by rw [he, hp]⟩
  | jump to => exact absurd (by rw [he, hp]) (h1 to)
  | split a b => exact absurd (by rw [he, hp]) (h2 a b)
  | save k => exact absurd (by rw [he, hp]) (h3 k)
  | assert w => exact absurd (by rw [he, hp]) (h4 w)

/-- What `add` makes of a list and its marks. -/
structure Closed (P : List Op) (points : List Nat) (i : Nat) (t : Thread) (L : List Thread)
    (M : Marks) (L' : List Thread) (M' : Marks) : Prop where
  grown : Grown i L M L' M'
  start : Marked M' i t.pc
  followed : ∀ v : Nat, M'[v]? = some (some i) → M[v]? = some (some i) ∨ Followed P points L' M' i v
  old : ∀ v j : Nat, M'[v]? = some (some j) → j = i ∨ M[v]? = some (some j)
  threads : ∀ u ∈ L', u ∈ L ∨ Waits P u.pc ∧ (Finishes P points u.pc i → Finishes P points t.pc i)
  left : unmarked i M' ≤ unmarked i M

theorem getElem_set_self {M : Marks} {pc i : Nat} (h : pc < M.length) :
    (M.set pc (some i))[pc]? = some (some i) := List.getElem?_set_self h

theorem grown_set {i pc : Nat} {L : List Thread} {M : Marks} (h : pc < M.length) :
    Grown i L M L (M.set pc (some i)) where
  threads _ ht := ht
  marks v hv := by
    by_cases he : pc = v
    · subst he; exact getElem_set_self h
    · rw [List.getElem?_set_ne he]; exact hv
  length := List.length_set

/-- An instruction that leads to one other: what adding the other does. -/
theorem Closed.one {i pc' : Nat} {t : Thread} {s : Slots} {L L' : List Thread} {M M' : Marks}
    (h : Closed P points i ⟨pc', s⟩ L (M.set t.pc (some i)) L' M') (hpc : t.pc < M.length)
    (hm : M[t.pc]? ≠ some (some i)) (hf : Marked M' i pc' → Followed P points L' M' i t.pc)
    (hl : Finishes P points pc' i → Finishes P points t.pc i) : Closed P points i t L M L' M' where
  grown := (grown_set hpc).trans h.grown
  start := .inl (h.grown.marks _ (getElem_set_self hpc))
  followed v hv := by
    rcases h.followed v hv with hv | hv
    · rcases getElem_set hv with ⟨rfl, -⟩ | hv
      · exact .inr (hf h.start)
      · exact .inl hv
    · exact .inr hv
  old v j hv := by
    rcases h.old v j hv with hv | hv
    · exact .inl hv
    · rcases getElem_set hv with ⟨-, h⟩ | hv
      · exact .inl h
      · exact .inr hv
  threads u hu := (h.threads u hu).imp_right fun hu => ⟨hu.1, fun hh => hl (hu.2 hh)⟩
  left := by have := h.left; have := unmarked_set hpc hm; omega

/-- An instruction that leads to nothing more: only its mark, and perhaps a thread. -/
theorem Closed.alone {i : Nat} {t : Thread} {L L' : List Thread} {M : Marks} (hpc : t.pc < M.length)
    (hm : M[t.pc]? ≠ some (some i)) (hL : L' = L ∨ L' = L ++ [t] ∧ Waits P t.pc)
    (hf : Followed P points L' (M.set t.pc (some i)) i t.pc) :
    Closed P points i t L M L' (M.set t.pc (some i)) where
  grown := by
    have := grown_set (i := i) (L := L) hpc
    refine ⟨fun u hu => ?_, this.marks, this.length⟩
    rcases hL with rfl | ⟨rfl, -⟩
    · exact hu
    · exact List.mem_append_left _ hu
  start := .inl (getElem_set_self hpc)
  followed v hv := by
    rcases getElem_set hv with ⟨rfl, -⟩ | hv
    · exact .inr hf
    · exact .inl hv
  old v j hv := by
    rcases getElem_set hv with ⟨-, h⟩ | hv
    · exact .inl h
    · exact .inr hv
  threads u hu := by
    rcases hL with rfl | ⟨rfl, hw⟩
    · exact .inl hu
    · rcases List.mem_append.1 hu with hu | hu
      · exact .inl hu
      · cases List.mem_singleton.1 hu; exact .inr ⟨hw, id⟩
  left := by have := unmarked_set hpc hm; omega

/-- `add` marks everything that the thread leads to at the position, and puts into the list the
threads that wait there. -/
theorem add_closed (i : Nat) : ∀ (n : Nat) (t : Thread) (L : List Thread) (M : Marks),
    unmarked i M < n → M.length = P.length →
      Closed P points i t L M (add P points i n t (L, M)).1 (add P points i n t (L, M)).2 := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro t L M hu hl
    unfold add
    by_cases hc : M.length ≤ t.pc ∨ M[t.pc]? = some (some i)
    · rw [ite_eq_left hc]
      exact ⟨⟨fun _ h => h, fun _ h => h, rfl⟩, hc.symm, fun _ h => .inl h, fun _ _ h => .inr h,
        fun _ h => .inl h, Nat.le_refl _⟩
    · rw [ite_eq_right hc]
      obtain ⟨h1, hm⟩ := not_or.1 hc
      have hpc : t.pc < M.length := by omega
      have hu' := unmarked_set hpc hm
      have hl' : (M.set t.pc (some i)).length = P.length := by rw [List.length_set, hl]
      dsimp only
      split
      · rename_i to hop
        refine .one (ih ⟨to, t.slots⟩ L _ (by omega) hl') hpc hm (fun h => ?_) fun h => ?_
        · unfold Followed; rw [hop]; exact h
        · exact h.imp' (· + 1) fun _ h => .jump hop h
      · rename_i a b hop
        have ha := ih ⟨a, t.slots⟩ L _ (by omega) hl'
        have hb := ih ⟨b, t.slots⟩ (add P points i n ⟨a, t.slots⟩ (L, M.set t.pc (some i))).1
          (add P points i n ⟨a, t.slots⟩ (L, M.set t.pc (some i))).2
          (by have := ha.left; omega) (by rw [ha.grown.length, hl'])
        generalize add P points i n ⟨a, t.slots⟩ (L, M.set t.pc (some i)) = st at ha hb ⊢
        obtain ⟨L1, M1⟩ := st
        dsimp only at ha hb ⊢
        generalize add P points i n ⟨b, t.slots⟩ (L1, M1) = st' at hb ⊢
        have hf : Followed P points st'.1 st'.2 i t.pc := by
          unfold Followed; rw [hop]; exact ⟨hb.grown.marked ha.start, hb.start⟩
        refine ⟨(grown_set hpc).trans (ha.grown.trans hb.grown),
          .inl (hb.grown.marks _ (ha.grown.marks _ (getElem_set_self hpc))), fun v hv => ?_,
          fun v j hv => ?_, fun u hu => ?_, ?_⟩
        · rcases hb.followed v hv with hv | hv
          · rcases ha.followed v hv with hv | hv
            · rcases getElem_set hv with ⟨rfl, -⟩ | hv
              · exact .inr hf
              · exact .inl hv
            · exact .inr (hb.grown.followed hv)
          · exact .inr hv
        · rcases hb.old v j hv with hv | hv
          · exact .inl hv
          · rcases ha.old v j hv with hv | hv
            · exact .inl hv
            · rcases getElem_set hv with ⟨-, h⟩ | hv
              · exact .inl h
              · exact .inr hv
        · rcases hb.threads u hu with hu | hu
          · rcases ha.threads u hu with hu | hu
            · exact .inl hu
            · exact .inr ⟨hu.1, fun h => (hu.2 h).imp' (· + 1) fun _ h => .first hop h⟩
          · exact .inr ⟨hu.1, fun h => (hu.2 h).imp' (· + 1) fun _ h => .second hop h⟩
        · have := ha.left; have := hb.left; omega
      · rename_i k hop
        refine .one (ih ⟨t.pc + 1, t.slots.set k (some i)⟩ L _ (by omega) hl') hpc hm
          (fun h => ?_) fun h => ?_
        · unfold Followed; rw [hop]; exact h
        · exact h.imp' (· + 1) fun _ h => .save hop h
      · rename_i w hop
        by_cases hw : holds w points i = true
        · rw [ite_eq_left hw]
          refine .one (ih ⟨t.pc + 1, t.slots⟩ L _ (by omega) hl') hpc hm (fun h => ?_) fun h => ?_
          · unfold Followed; rw [hop]; exact fun _ => h
          · exact h.imp' (· + 1) fun _ h => .assert hop hw h
        · rw [ite_eq_right hw]
          refine .alone hpc hm (.inl rfl) ?_
          unfold Followed; rw [hop]; exact fun h => absurd h hw
      · rename_i h1 h2 h3 h4
        have hw : Waits P t.pc := waits_or (by omega) h1 h2 h3 h4
        refine .alone hpc hm (.inr ⟨rfl, hw⟩) ?_
        unfold Followed
        rcases hw with hw | ⟨rs, hw⟩ <;> rw [hw] <;> exact ⟨t, by simp, rfl⟩

/-! ## One position after another -/

/-- The list that the machine has for the position `i`, with its marks. -/
structure Ready (P : List Op) (points : List Nat) (i : Nat) (L : List Thread) (M : Marks) : Prop where
  length : M.length = P.length
  followed : ∀ v : Nat, M[v]? = some (some i) → Followed P points L M i v
  old : ∀ v j : Nat, M[v]? = some (some j) → j ≤ i
  waits : ∀ t ∈ L, Waits P t.pc

theorem Ready.add {i : Nat} {t : Thread} {L : List Thread} {M : Marks} (h : Ready P points i L M) :
    Ready P points i (Regex.add P points i (P.length + 1) t (L, M)).1
      (Regex.add P points i (P.length + 1) t (L, M)).2 := by
  have hc := add_closed (P := P) (points := points) i (P.length + 1) t L M
    (by have : unmarked i M ≤ M.length := List.countP_le_length
        have := h.length; omega) h.length
  refine ⟨hc.grown.length.trans h.length, fun v hv => ?_, fun v j hv => ?_, fun u hu => ?_⟩
  · exact (hc.followed v hv).elim (fun hv => hc.grown.followed (h.followed v hv)) id
  · exact (hc.old v j hv).elim (fun h => by omega) (h.old v j)
  · exact (hc.threads u hu).elim (h.waits u) (·.1)

theorem Ready.added {i : Nat} {t : Thread} {L : List Thread} {M : Marks} (h : Ready P points i L M) :
    Closed P points i t L M (Regex.add P points i (P.length + 1) t (L, M)).1
      (Regex.add P points i (P.length + 1) t (L, M)).2 :=
  add_closed i (P.length + 1) t L M
    (by have : unmarked i M ≤ M.length := List.countP_le_length
        have := h.length; omega) h.length

/-- A thread that leads to a match, among those of a list. -/
def Alive (P : List Op) (points : List Nat) (i : Nat) (L : List Thread) : Prop :=
  ∃ t ∈ L, Finishes P points t.pc i

theorem hit_lt {rs : List (Nat × Nat)} {i : Nat} (h : hit points rs i = true) :
    i < points.length := by
  rcases Nat.lt_or_ge i points.length with hl | hl
  · exact hl
  · unfold hit at h; rw [List.getElem?_eq_none hl] at h; cases h

/-- One position: a thread of the list leads to a match exactly when one of them is done, or
one of the next list leads to a match, unless a thread that is done cut the list there. -/
theorem turn_alive (i : Nat) : ∀ (ts L : List Thread) (M : Marks), (∀ t ∈ ts, Waits P t.pc) →
    Ready P points (i + 1) L M →
    Ready P points (i + 1) (turn P points i ts (L, M)).1.1 (turn P points i ts (L, M)).1.2 ∧
    (Alive P points i ts → (turn P points i ts (L, M)).2 ≠ none ∨
      i < points.length ∧ Alive P points (i + 1) (turn P points i ts (L, M)).1.1) ∧
    (Alive P points (i + 1) L → Alive P points (i + 1) (turn P points i ts (L, M)).1.1) ∧
    ((turn P points i ts (L, M)).2 ≠ none → Alive P points i ts) ∧
    (Alive P points (i + 1) (turn P points i ts (L, M)).1.1 →
      Alive P points i ts ∨ Alive P points (i + 1) L) := by
  intro ts
  induction ts with
  | nil =>
    intro L M _ h
    exact ⟨h, fun ⟨_, h, _⟩ => (by cases h), id, fun h => absurd rfl h, .inr⟩
  | cons t ts ih =>
    intro L M hw h
    have cons : Alive P points i ts → Alive P points i (t :: ts) :=
      fun ⟨v, hv, h⟩ => ⟨v, List.mem_cons_of_mem _ hv, h⟩
    have hts : ∀ u ∈ ts, Waits P u.pc := fun u hu => hw u (List.mem_cons_of_mem _ hu)
    unfold turn
    rcases hw t List.mem_cons_self with hop | ⟨rs, hop⟩
    · rw [hop]
      have : Alive P points i (t :: ts) := ⟨t, List.mem_cons_self, 0, .done hop⟩
      exact ⟨h, fun _ => .inl (fun h => by cases h), id, fun _ => this, fun _ => .inl this⟩
    · rw [hop]
      dsimp only
      have hcase : ∀ {n}, Ends P points n t.pc i →
          hit points rs i = true ∧ Finishes P points (t.pc + 1) (i + 1) := fun h => by
        obtain ⟨h1, m, -, h2⟩ := h.of_cls hop
        exact ⟨h1, m, h2⟩
      by_cases hh : hit points rs i = true
      · rw [ite_eq_left hh]
        have hr := h.add (t := ⟨t.pc + 1, t.slots⟩)
        have hc := h.added (t := ⟨t.pc + 1, t.slots⟩)
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih _ _ hts hr
        refine ⟨r1, ?_, fun ⟨u, hu, hl⟩ => r3 ⟨u, hc.grown.threads u hu, hl⟩, fun h => cons (r4 h),
          fun h => ?_⟩
        · rintro ⟨u, hu, n, hl⟩
          rcases List.mem_cons.1 hu with rfl | hu
          · exact .inr ⟨hit_lt hh, r3 (leads_thread hr.length hr.followed hc.start (hcase hl).2)⟩
          · exact r2 ⟨u, hu, n, hl⟩
        · rcases r5 h with h | ⟨u, hu, hl⟩
          · exact .inl (cons h)
          · rcases hc.threads u hu with hu | hu
            · exact .inr ⟨u, hu, hl⟩
            · obtain ⟨n, hl⟩ := hu.2 hl
              exact .inl ⟨t, List.mem_cons_self, n + 1, .cls hop hh hl⟩
      · rw [ite_eq_right hh]
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih _ _ hts h
        refine ⟨r1, ?_, r3, fun h => cons (r4 h), fun h => (r5 h).imp_left cons⟩
        rintro ⟨u, hu, n, hl⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact absurd (hcase hl).1 hh
        · exact r2 ⟨u, hu, n, hl⟩

theorem loop_isSome {empty : Slots} : ∀ (n i : Nat) (now : List Thread) (M : Marks)
    (found : Option Slots), i + n = points.length + 1 → Ready P points i now M →
    (loop P points empty n i now M found ≠ none ↔ found ≠ none ∨ Alive P points i now ∧ 0 < n ∨
      ∃ j, i < j ∧ j ≤ points.length ∧ Finishes P points 0 j) := by
  intro n
  induction n with
  | zero =>
    intro i now M found hi _
    unfold loop
    refine ⟨.inl, ?_⟩
    rintro (h | ⟨-, h⟩ | ⟨j, h1, h2, -⟩)
    · exact h
    · omega
    · omega
  | succ n ih =>
    intro i now M found hi hr
    unfold loop
    by_cases hc : now = [] ∧ found ≠ none
    · rw [ite_eq_left hc]
      exact ⟨.inl, fun _ => hc.2⟩
    · rw [ite_eq_right hc]
      dsimp only
      have hM : Ready P points (i + 1) [] M := by
        refine ⟨hr.length, fun v hv => ?_, fun v j hv => ?_, fun t ht => by cases ht⟩
        · have := hr.old v _ hv; omega
        · have := hr.old v _ hv; omega
      obtain ⟨r1, r2, -, r4, r5⟩ := turn_alive i now [] M hr.waits hM
      generalize turn P points i now ([], M) = r at r1 r2 r4 r5 ⊢
      obtain ⟨⟨L1, M1⟩, f⟩ := r
      dsimp only at r1 r2 r4 r5 ⊢
      have r5 : Alive P points (i + 1) L1 → Alive P points i now := fun h =>
        (r5 h).resolve_right fun ⟨_, h, _⟩ => by cases h
      by_cases hf : f.or found = none ∧ i < points.length
      · rw [ite_eq_left hf]
        obtain ⟨hf, hi'⟩ := hf
        have hfn : f = none := by cases f with
          | none => rfl
          | some _ => cases hf
        subst hfn
        have hfound : found = none := hf
        subst hfound
        have ha := r1.add (t := ⟨0, empty⟩)
        have hc := r1.added (t := ⟨0, empty⟩)
        rw [show (Option.none.or Option.none : Option Slots) = none from rfl, ih _ _ _ _ (by omega) ha]
        constructor
        · rintro (h | ⟨⟨u, hu, hl⟩, -⟩ | ⟨j, h1, h2, h3⟩)
          · exact absurd rfl h
          · rcases hc.threads u hu with hu | hu
            · exact .inr (.inl ⟨r5 ⟨u, hu, hl⟩, by omega⟩)
            · exact .inr (.inr ⟨i + 1, by omega, by omega, hu.2 hl⟩)
          · exact .inr (.inr ⟨j, by omega, h2, h3⟩)
        · rintro (h | ⟨h, -⟩ | ⟨j, h1, h2, h3⟩)
          · exact absurd rfl h
          · rcases r2 h with h | ⟨-, u, hu, hl⟩
            · exact absurd rfl h
            · exact .inr (.inl ⟨⟨u, hc.grown.threads u hu, hl⟩, by omega⟩)
          · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h | h
            · obtain rfl : j = i + 1 := h.symm
              exact .inr (.inl ⟨leads_thread ha.length ha.followed hc.start h3, by omega⟩)
            · exact .inr (.inr ⟨j, h, h2, h3⟩)
      · rw [ite_eq_right hf, ih _ _ _ _ (by omega) r1]
        by_cases hff : f.or found = none
        · have hn : n = 0 := by have : ¬ i < points.length := fun h => hf ⟨hff, h⟩; omega
          subst hn
          have hfn : f = none := by cases f with
            | none => rfl
            | some _ => cases hff
          subst hfn
          have hfound : found = none := hff
          subst hfound
          constructor
          · rintro (h | ⟨-, h⟩ | ⟨j, h1, h2, -⟩)
            · exact absurd rfl h
            · omega
            · omega
          · rintro (h | ⟨h, -⟩ | ⟨j, h1, h2, -⟩)
            · exact absurd rfl h
            · rcases r2 h with h | ⟨h, -⟩
              · exact absurd rfl h
              · omega
            · omega
        · refine ⟨fun _ => ?_, fun _ => .inl hff⟩
          cases f with
          | none => exact .inl hff
          | some s => exact .inr (.inl ⟨r4 (fun h => by cases h), by omega⟩)

theorem ready_nil (start : Nat) :
    Ready P points start [] (List.replicate P.length none) := by
  have h : ∀ (v j : Nat), (List.replicate P.length (none : Option Nat))[v]? ≠ some (some j) := by
    intro v j h
    rw [List.getElem?_replicate] at h
    split at h <;> cases h
  exact ⟨List.length_replicate, fun v hv => absurd hv (h v _), fun v j hv => absurd hv (h v j),
    fun t ht => by cases ht⟩

/-- `search` gives a match exactly when a way through the program leads to one, from a position
between the start and the end of the text. -/
theorem search_leads {empty : Slots} {start : Nat} (hs : start ≤ points.length) :
    search P points empty start ≠ none ↔ ∃ j, start ≤ j ∧ j ≤ points.length ∧ Finishes P points 0 j := by
  have hr := (ready_nil (P := P) (points := points) start).add (t := ⟨0, empty⟩)
  have hc := (ready_nil (P := P) (points := points) start).added (t := ⟨0, empty⟩)
  unfold search
  dsimp only
  rw [loop_isSome _ _ _ _ _ (by omega) hr]
  constructor
  · rintro (h | ⟨⟨u, hu, hl⟩, -⟩ | ⟨j, h1, h2, h3⟩)
    · exact absurd rfl h
    · rcases hc.threads u hu with hu | hu
      · cases hu
      · exact ⟨start, Nat.le_refl _, hs, hu.2 hl⟩
    · exact ⟨j, by omega, h2, h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact .inr (.inl ⟨leads_thread hr.length hr.followed hc.start h3, by omega⟩)
    · exact .inr (.inr ⟨j, h1, h2, h3⟩)

/-- A search finds a match exactly when some part of the text from its start on is one that
the pattern matches, whatever the pattern repeats (std.regex-matching). -/
theorem search_isSome {n : Node} (hn : inBounds n = true) {empty : Slots} {start : Nat}
    (hs : start ≤ points.length) : (search (program n) points empty start).isSome = true ↔
      ∃ j e, start ≤ j ∧ j ≤ points.length ∧ Lang points n j e := by
  rw [Option.isSome_iff_ne_none, search_leads hs]
  have hp : program n = .save 0 :: (code n 1 ++ [.save 1, .done]) := by
    unfold program; rw [emit_eq]; simp
  have hh : Here (program n) 0 (.save 0 :: (code n 1 ++ [.save 1, .done])) := by
    intro m _; rw [hp, Nat.zero_add]
  obtain ⟨h0, h1⟩ := here_cons hh
  obtain ⟨h1, h2⟩ := here_append h1
  rw [length_code] at h2
  obtain ⟨h2, h3⟩ := here_cons h2
  have h3 := (here_cons h3).1
  have hm := matching_code (P := program n) (points := points) n hn 1 h1
  constructor
  · rintro ⟨j, h4, h5, k, h⟩
    obtain ⟨m, -, h⟩ := h.of_save h0
    obtain ⟨e, _, -, hl, -⟩ := (hm j).1 m h
    exact ⟨j, e, h4, h5, hl⟩
  · rintro ⟨j, e, h4, h5, hl⟩
    obtain ⟨m, h⟩ := (hm j).2 e _ hl (.save h2 (.done h3))
    exact ⟨j, h4, h5, m + 1, .save h0 h⟩

end Stilt.Library.Regex
