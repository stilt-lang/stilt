import Stilt.Edits.Sound

/-!
# Which edits are patched, and which start the program again

`respond` is what `stilt run` does with an edit of the program that it runs. It patches one that
keeps what running code relies on (run.patches), starts the program again at one that doesn't
(run.starting-again), and does nothing with one that leaves errors or no `main`. `session` runs a
program through any list of edits, and `session_ok` proves of it that no run in it goes wrong and
that what each run wrote stays written.
-/

namespace Stilt.Edits.Live

/-! ## The condition, decided -/

/-- Two lists of declarations agree, as `g` reads them, on every name of the first. -/
theorem lookups_agree {κ β γ : Type} [BEq κ] [LawfulBEq κ] (g : β → γ) (l l' : List (κ × β)) :
    (∀ p ∈ l, (l'.lookup p.1).map g = (l.lookup p.1).map g) ↔
      ∀ k v, l.lookup k = some v → ∃ v', l'.lookup k = some v' ∧ g v' = g v := by
  constructor
  · intro h k v hk
    have hm : ∃ p ∈ l, p.1 = k := by
      obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.1 hk
      exact ⟨(k, v), by simp, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hm
    have := h p hp
    rw [hk] at this
    exact Option.map_eq_some_iff.1 this
  · intro h p hp
    cases hv : l.lookup p.1 with
    | none =>
      have := List.lookup_eq_none_iff.1 hv p hp
      simp at this
    | some v =>
      obtain ⟨v', hv', hg⟩ := h p.1 v hv
      simp [hv', hg]

theorem keeps_iff (P P' : Prog) : Keeps P P' ↔
    (∀ p ∈ P.types, (P'.types.lookup p.1).map id = (P.types.lookup p.1).map id) ∧
      (∀ p ∈ P.fns, (P'.fns.lookup p.1).map (fun f => (f.arg, f.res)) =
        (P.fns.lookup p.1).map fun f => (f.arg, f.res)) ∧
      ∀ p ∈ P.consts,
        (P'.consts.lookup p.1).map Const.type = (P.consts.lookup p.1).map Const.type := by
  rw [lookups_agree, lookups_agree, lookups_agree]
  constructor
  · intro h
    refine ⟨fun R τ hR => ⟨τ, h.types R τ hR, rfl⟩, fun k f hf => ?_, h.consts⟩
    obtain ⟨f', hf', ha, hr⟩ := h.fns k f hf
    exact ⟨f', hf', by rw [ha, hr]⟩
  · rintro ⟨ht, hf, hc⟩
    refine ⟨fun R τ hR => ?_, fun k f hk => ?_, hc⟩
    · obtain ⟨τ', hτ', h⟩ := ht R τ hR
      cases h
      exact hτ'
    · obtain ⟨f', hf', h⟩ := hf k f hk
      exact ⟨f', hf', congrArg Prod.fst h, congrArg Prod.snd h⟩

instance (P P' : Prog) : Decidable (Keeps P P') := decidable_of_iff _ (keeps_iff P P').symm

/-! ## Edits -/

/-- An edit of the program's files: its moment, and the program that it leaves, none when it leaves
errors. -/
structure Edit where
  time : Nat
  program : Option Prog

/-- What `stilt run` does with an edit. -/
inductive Response where
  /-- The program goes on with the code that it has. -/
  | goesOn
  /-- The edit is patched: the program goes on, and its later calls run the code of `P`. -/
  | patched (P : Prog)
  /-- The program stops where it is, and `P` runs from its start. -/
  | again (P : Prog)

/-- **An edit starts the program again exactly when it changes what running code relies on**
(run.starting-again), among those that leave a program without errors and with its `main`. One that
keeps it is patched, and any other patches nothing (run.patches). -/
def respond (P : Prog) : Option Prog → Response
  | some P' => if P'.HasMain then if Keeps P P' then .patched P' else .again P' else .goesOn
  | none => .goesOn

/-- The code in force once the edit at the moment `t` is patched. -/
def patch (code : Nat → Prog) (t : Nat) (P : Prog) : Nat → Prog :=
  fun u => if u < t then code u else P

/-- **The run of a program whose files are edited while it runs**, from the state `s`: `code` is in
force, and `P` is the last program patched. An edit that starts the program again stops the run at
its moment. The next run begins with no variable and no constant of the last one, and after what
it wrote. When the program ends first, `stilt run` ends. -/
def session (n : Nat) : List Edit → (Nat → Prog) → Prog → State → Res
  | [], code, _, s => Live.run ⟨code, none⟩ n s
  | e :: es, code, P, s =>
    match respond P e.program with
    | .goesOn => session n es code P s
    | .patched P' => session n es (patch code e.time P') P' s
    | .again P' =>
      match Live.run ⟨code, some e.time⟩ n s with
      | .stopped s' => session n es (fun _ => P') P' { now := s'.now, out := s'.out }
      | r => r

/-- The programs of `code` are those that edits patched, up to `P`. -/
structure InForce (code : Nat → Prog) (P : Prog) : Prop where
  checks : ∀ t, (code t).Checks
  keeps : ∀ t u, t ≤ u → Keeps (code t) (code u)
  last : ∀ t, Keeps (code t) P
  main : ∀ t, (code t).HasMain

theorem InForce.start {P : Prog} (h : P.Checks) (hm : P.HasMain) : InForce (fun _ => P) P :=
  ⟨fun _ => h, fun _ _ _ => .refl P, fun _ => .refl P, fun _ => hm⟩

theorem InForce.patch {code : Nat → Prog} {P P' : Prog} (h : InForce code P) (hc : P'.Checks)
    (hm : P'.HasMain) (hk : Keeps P P') (t : Nat) : InForce (patch code t P') P' where
  checks u := by
    unfold Live.patch
    split
    · exact h.checks u
    · exact hc
  keeps u v huv := by
    unfold Live.patch
    split <;> split
    · exact h.keeps u v huv
    · exact (h.last u).trans hk
    · rename_i hu hv
      exact absurd (Nat.lt_of_le_of_lt huv hv) hu
    · exact .refl P'
  last u := by
    unfold Live.patch
    split
    · exact (h.last u).trans hk
    · exact .refl P'
  main u := by
    unfold Live.patch
    split
    · exact h.main u
    · exact hm

/-- How a session that began in the state `s` ends: its last run ends, after everything that the
runs before it wrote, or it needs more fuel. -/
def Ends (s : State) : Res → Prop
  | .done v _ s' => v = .unit ∧ s.out <+: s'.out
  | .outOfFuel => True
  | _ => False

theorem Outcome.ends {L : Live} {s : State} {r : Res} (h : Outcome L [] .unit s r)
    (hr : ∀ s', r ≠ .stopped s') : Ends s r := by
  cases r with
  | done v ρ s' =>
    obtain ⟨ha, hv, _⟩ := h
    cases hv
    exact ⟨rfl, ha.2⟩
  | stopped s' => exact absurd rfl (hr s')
  | outOfFuel => trivial
  | stuck => exact h

/-- **No list of edits makes a running program go wrong, and what it wrote stays written**
(run.patches, run.starting-again). Each edit is made at any moment and leaves any program, one
without errors when it leaves one. The runs of the session are never stuck: the program that it
patches goes on, and the one that it starts again runs after the output of the runs before.

Missing from run.patches: the report of an edit's errors, and `run --profile`, which takes in no
edit.

Missing from run.starting-again: the declarations of traits and effects and the facts of bodies that
callers follow, which this language has none of, the answers of `Hash`, `Eq` and `Ord`, which
`Stilt.Edits.Keys` takes alone, the arguments, which `main` gets again, and the note. -/
theorem session_ok (n : Nat) : ∀ (es : List Edit) (code : Nat → Prog) (P : Prog) (s : State),
    (∀ e ∈ es, ∀ P', e.program = some P' → P'.Checks) → InForce code P → s.consts = [] →
    Ends s (session n es code P s)
  | [], code, P, s, _, h, hs => by
    have ho := Live.run_ok (L := ⟨code, none⟩) ⟨h.checks, h.keeps⟩ (h.main _)
      (fun c v hc => by rw [hs] at hc; exact nomatch hc) n
    refine ho.ends fun s' hr => ?_
    unfold session at ho
    rw [hr] at ho
    exact absurd ho.2 (by simp)
  | e :: es, code, P, s, he, h, hs => by
    have hes := fun e' h' => he e' (List.mem_cons_of_mem _ h')
    unfold session
    cases hr : respond P e.program with
    | goesOn => exact session_ok n es code P s hes h hs
    | patched P' =>
      obtain ⟨hp, hm, hk⟩ := respond_patched hr
      exact session_ok n es _ P' s hes
        (h.patch (he e List.mem_cons_self P' hp) hm hk e.time) hs
    | again P' =>
      obtain ⟨hp, hm⟩ := respond_again hr
      have ho := Live.run_ok (L := ⟨code, some e.time⟩) ⟨h.checks, h.keeps⟩ (h.main _)
        (fun c v hc => by rw [hs] at hc; exact nomatch hc) n
      dsimp only
      split
      · rename_i s' hs'
        rw [hs'] at ho
        have := session_ok n es (fun _ => P') P' { now := s'.now, out := s'.out } hes
          (.start (he e List.mem_cons_self P' hp) hm) rfl
        generalize session n es (fun _ => P') P' { now := s'.now, out := s'.out } = r at this
        cases r with
        | done v ρ s'' => exact ⟨this.1, ho.1.2.trans this.2⟩
        | _ => exact this
      · rename_i hr'
        exact ho.ends hr'
where
  respond_patched {P : Prog} {o : Option Prog} {P' : Prog} (h : respond P o = .patched P') :
      o = some P' ∧ P'.HasMain ∧ Keeps P P' := by
    unfold respond at h
    split at h
    · split at h
      · split at h
        · cases h
          exact ⟨rfl, by assumption, by assumption⟩
        · cases h
      · cases h
    · cases h
  respond_again {P : Prog} {o : Option Prog} {P' : Prog} (h : respond P o = .again P') :
      o = some P' ∧ P'.HasMain := by
    unfold respond at h
    split at h
    · split at h
      · split at h
        · cases h
        · cases h
          exact ⟨rfl, by assumption⟩
      · cases h
    · cases h

/-- An edit that leaves errors, or no `main`, changes nothing: the program goes on with the code of
the last edit that was patched (run.patches). -/
theorem faulty_edit_changes_nothing {n : Nat} {e : Edit} {es : List Edit} {code : Nat → Prog}
    {P : Prog} {s : State} (h : ∀ P', e.program = some P' → ¬P'.HasMain) :
    session n (e :: es) code P s = session n es code P s := by
  have hr : respond P e.program = .goesOn := by
    unfold respond
    split
    · rename_i P' hP
      simp only [h P' hP, ↓reduceIte]
    · rfl
  conv => lhs; unfold session
  rw [hr]

end Stilt.Edits.Live
