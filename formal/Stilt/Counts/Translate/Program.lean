import Stilt.Counts.Runs
import Stilt.Counts.Translate.Every

/-!
# A translated program shows what the calculus's program does

`translated`: when a program of the fragment ends, its translation, run over the counted heap,
prints the same text, whenever cycles are collected, meets no fault, and frees all that it made.
`translated_panics`: when it panics, the translation prints the same text and panics alike. Both
leave out a run that comes to a list of 2^63 elements (`Overlong`).
-/

namespace Stilt

namespace Counts

namespace Translate

variable {p : Program} {P : Prog} {fuel : Nat} {input : String} {v : Value} {k : PanicKind}
  {ρ : List (Name × Value)} {w : Stilt.World}

/-- Where `main` runs. -/
def mainSite : Site := ⟨0, [], [], []⟩

/-- The run of `P` comes to the length of a list of 2^63 elements or more, which stops it. The
calculus's lists have any length, and no machine holds this one. The theorems below are about the
other runs. -/
def Overlong (P : Prog) (inp : List Int64) : Prop := Vast P (mainSite.at 0 [] ⟨[], inp⟩)

/-- The code of `main` does what `main` does, from the program's start. -/
theorem main_post (hc : compile p = some P) (input : String) (inp : List Int64) (fuel : Nat) :
    ∃ m : List Instr, instr? P 0 m.length = some (.ret [0]) ∧
      Post P (known p) mainSite ⟨[], .unit⟩ (none, none) [] 0 m.length [] (InReg (known p) .unit 0)
        (mainSite.at 0 [] ⟨[], inp⟩)
        (eval p.decls Copy.memory fuel p.main ([], .start input)) := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨m, hm, fs, hfs, rfl⟩ := hc
  have ht : Table ((m ++ [.ret [0]]) :: fs) (known p) := fun k d hd => by
    obtain ⟨c, h₁, h₂⟩ := (mapM_get hfs).2 k d hd
    exact ⟨c, h₁, by simpa using h₂⟩
  have hat : CodeAt ((m ++ [.ret [0]]) :: fs) mainSite.fn 0 (m ++ [.ret [0]]) := fun i j hj => by
    show (some (m ++ [Instr.ret [0]]) >>= (·[0 + i]?)) = _
    rw [Nat.zero_add]; exact hj
  have hp := sim ht fuel mainSite ⟨[], .unit⟩ (none, none) p.main .unit [] 0 0 m []
    (.start input) [] ⟨[], inp⟩ hm hat.left .nil ⟨List.nodup_nil, by simp, by simp⟩ rfl
  have hl := hat.right.head
  rw [Nat.zero_add] at hp hl
  exact ⟨m, hl, hp⟩

/-- Over values, the translation of a program that ends prints what the program does, and ends. -/
theorem ends (hc : compile p = some P) (h : p.runCopy fuel input = .done v (ρ, w))
    {inp : List Int64} (hs : ¬ Overlong P inp) :
    ∃ n wd, means P n inp = (none, true, wd) ∧ w.out = text wd.out := by
  obtain ⟨m, hl, hp⟩ := main_post hc input inp fuel
  replace hp := hp.resolve_left hs
  -- The last return, from wherever it is.
  have last : ∀ {pc q : Nat} {R : List Val} {wd : World},
      Star P (mainSite.at 0 [] ⟨[], inp⟩) (mainSite.at pc R wd) →
      instr? P 0 pc = some (.ret [q]) → ∃ n, means P n inp = (none, true, wd) := by
    intro pc q R wd s hi
    obtain ⟨n, hn⟩ := (s.trans (s₂ := ⟨[], [], wd⟩) (.one hi rfl)).run
    exact ⟨n, by
      show shown (Counts.run byValue _ _ n (mainSite.at 0 [] ⟨[], inp⟩)) = _
      rw [hn]; rfl⟩
  have h' : (eval p.decls Copy.memory fuel p.main ([], .start input)).leaveBody =
    .done v (ρ, w) := h
  generalize eval p.decls Copy.memory fuel p.main ([], .start input) = o at hp h'
  match o, hp with
  | .done v' (ρ', w'), ⟨R, wd, s, _, _, _, hw⟩ =>
    cases h'
    obtain ⟨n, hn⟩ := last s hl
    exact ⟨n, wd, hn, hw⟩
  | .jumped (.ret v') (ρ', w'), ⟨pc, q, R, wd, s, hi, _, _, _, hw⟩ =>
    cases h'
    obtain ⟨n, hn⟩ := last s hi
    exact ⟨n, wd, hn, hw⟩
  | .jumped .brk _, _ | .jumped .cont _, _ | .panicked .., _ | .outOfFuel, _ | .stuck, _ => cases h'

/-- Over values, the translation of a program that panics prints what the program does before the
panic, and stops with its kind. -/
theorem panics_alike (hc : compile p = some P) (h : p.runCopy fuel input = .panicked k (ρ, w))
    {inp : List Int64} (hs : ¬ Overlong P inp) :
    ∃ n wd, means P n inp = (some (.panic k), false, wd) ∧ w.out = text wd.out := by
  obtain ⟨m, _, hp⟩ := main_post hc input inp fuel
  replace hp := hp.resolve_left hs
  have h' : (eval p.decls Copy.memory fuel p.main ([], .start input)).leaveBody =
    .panicked k (ρ, w) := h
  generalize eval p.decls Copy.memory fuel p.main ([], .start input) = o at hp h'
  match o, hp with
  | .panicked k' (ρ', w'), ⟨_, wd, ⟨t, s, hs, ht⟩, _, hw⟩ =>
    cases h'
    subst ht
    obtain ⟨n, hn⟩ := s.run
    refine ⟨n + 1, t.world, ?_, hw⟩
    show shown (Counts.run byValue _ _ (n + 1) (mainSite.at 0 [] ⟨[], inp⟩)) = _
    rw [run_snoc hn hs]
    -- A run that has ended takes no step, so it doesn't stop.
    cases hf : t.frames with
    | nil => simp [step, hf] at hs
    | cons => simp [shown, hf]
  | .done .., _ | .jumped (.ret _) _, _ | .jumped .brk _, _ | .jumped .cont _, _ | .outOfFuel, _
  | .stuck, _ => cases h'

/-- **A program of the calculus, translated and run over the counted heap, prints what the
calculus says** (builds.same-meaning, for the programs that `compile` takes and that end with a
value), at whatever points cycles are collected. It ends without a fault, and once its last cycles
are collected nothing that it made is left (cycles.freeing-is-unseen and cycles.freeing). -/
theorem translated (hc : compile p = some P) (h : p.runCopy fuel input = .done v (ρ, w))
    {inp : List Int64} (hs : ¬ Overlong P inp) : ∃ n wd, w.out = text wd.out ∧ ∀ sched : Nat → Bool,
      shown (runs P sched n inp) = (none, true, wd) ∧
        ∀ a, ¬ Live (runs P sched n inp).2.mem.collect.heap a := by
  obtain ⟨n, wd, hm, hw⟩ := ends hc h hs
  refine ⟨n, wd, hw, fun sched => ?_⟩
  have hs := (runs_same P sched n inp).trans hm
  refine ⟨hs, ended_empty P sched n inp ?_⟩
  have := congrArg (fun q => q.2.1) hs
  simpa [shown] using this

/-- **A program that panics, translated, prints what it does before the panic, and panics with the
same kind** (effects.panic-kinds, numbers.integer-panics), at whatever points cycles are collected.
So no write in place that comes before the panic shows where a copy wouldn't. At the panic, the
heap holds only what the calls that haven't returned reach, once cycles are collected. -/
theorem translated_panics (hc : compile p = some P)
    (h : p.runCopy fuel input = .panicked k (ρ, w)) {inp : List Int64} (hs : ¬ Overlong P inp) :
    ∃ n wd, w.out = text wd.out ∧ ∀ sched : Nat → Bool,
      shown (runs P sched n inp) = (some (.panic k), false, wd) ∧
        ∀ a, Live (runs P sched n inp).2.mem.collect.heap a →
          Reached (runs P sched n inp).2.mem.collect.heap
            ((runs P sched n inp).2.frames.flatMap (·.regs)) a := by
  obtain ⟨n, wd, hm, hw⟩ := panics_alike hc h hs
  exact ⟨n, wd, hw, fun sched => ⟨(runs_same P sched n inp).trans hm,
    fun a ha => runs_reached P sched n inp a ha⟩⟩

end Translate

end Counts

end Stilt
