import Stilt.Counts.Runs
import Stilt.Counts.Translate.Every

/-!
# A translated program shows what the calculus's program does

`translated`: when a program of the fragment ends, its translation, run over the counted heap,
prints the same text, whenever cycles are collected, meets no fault, and frees all that it made.
-/

namespace Stilt

namespace Counts

namespace Translate

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → ∀ (k : Nat) a, l[k]? = some a → ∃ b, f a = some b ∧ l'[k]? = some b
  | [], _, _, _, _, h => by simp at h
  | x :: l, l', hm, k, a, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨b, hb, bs, hbs, he⟩ := hm
    cases he
    cases k with
    | zero => cases h; exact ⟨b, hb, rfl⟩
    | succ k =>
      obtain ⟨b', h₁, h₂⟩ := mapM_get hbs k a (by simpa using h)
      exact ⟨b', h₁, by simpa using h₂⟩

variable {p : Program} {P : Prog} {fuel : Nat} {input : String} {v : Value}
  {ρ : List (Name × Value)} {w : Stilt.World}

/-- Over values, the translation of a program that ends prints what the program does, and ends. -/
theorem ends (hc : compile p = some P) (h : p.runCopy fuel input = .done v (ρ, w))
    (inp : List Int64) : ∃ n wd, means P n inp = (none, true, wd) ∧ w.out = text wd.out := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨m, hm, fs, hfs, rfl⟩ := hc
  have ht : Table ((m ++ [.ret [0]]) :: fs) p.decls := fun k d hd => by
    obtain ⟨c, h₁, h₂⟩ := mapM_get hfs k d hd
    exact ⟨c, h₁, by simpa using h₂⟩
  let K : Site := ⟨0, [], [], []⟩
  have hat : CodeAt ((m ++ [.ret [0]]) :: fs) K.fn 0 (m ++ [.ret [0]]) := fun i j hj => by
    show (some (m ++ [Instr.ret [0]]) >>= (·[0 + i]?)) = _
    rw [Nat.zero_add]; exact hj
  have hp := sim ht fuel K [] none p.main [] 0 0 m [] (.start input) [] ⟨[], inp⟩ hm hat.left .nil
    ⟨List.nodup_nil, by simp, by simp⟩ rfl
  -- The last return, from wherever it is.
  have last : ∀ {pc q : Nat} {R : List Val} {wd : World},
      Star ((m ++ [.ret [0]]) :: fs) (K.at 0 [] ⟨[], inp⟩) (K.at pc R wd) →
      instr? ((m ++ [.ret [0]]) :: fs) K.fn pc = some (.ret [q]) →
        ∃ n, means ((m ++ [.ret [0]]) :: fs) n inp = (none, true, wd) := by
    intro pc q R wd s hi
    obtain ⟨n, hn⟩ := (s.trans (s₂ := ⟨[], [], wd⟩) (.one hi rfl)).run
    exact ⟨n, by
      show shown (Counts.run byValue _ _ n (K.at 0 [] ⟨[], inp⟩)) = _
      rw [hn]; rfl⟩
  have h' : (eval p.decls Copy.memory fuel p.main ([], .start input)).leaveBody =
    .done v (ρ, w) := h
  generalize eval p.decls Copy.memory fuel p.main ([], .start input) = o at hp h'
  match o, hp with
  | .done v' (ρ', w'), ⟨R, wd, s, _, _, _, hw⟩ =>
    cases h'
    obtain ⟨n, hn⟩ := last s hat.right.head
    exact ⟨n, wd, hn, hw⟩
  | .jumped (.ret v') (ρ', w'), ⟨pc, q, R, wd, s, hi, _, _, _, hw⟩ =>
    cases h'
    obtain ⟨n, hn⟩ := last s hi
    exact ⟨n, wd, hn, hw⟩
  | .jumped .brk _, _ | .jumped .cont _, _ | .raised .., _ | .panicked .., _ | .performed .., _
  | .outOfFuel, _ | .stuck, _ => cases h'

/-- **A program of the calculus, translated and run over the counted heap, prints what the
calculus says** (builds.same-meaning, for the programs that `compile` takes and that end with a
value), at whatever points cycles are collected. It ends without a fault, and once its last cycles
are collected nothing that it made is left (cycles.freeing-is-unseen and cycles.freeing). -/
theorem translated (hc : compile p = some P) (h : p.runCopy fuel input = .done v (ρ, w))
    (inp : List Int64) : ∃ n wd, w.out = text wd.out ∧ ∀ sched : Nat → Bool,
      shown (runs P sched n inp) = (none, true, wd) ∧
        ∀ a, ¬ Live (runs P sched n inp).2.mem.collect.heap a := by
  obtain ⟨n, wd, hm, hw⟩ := ends hc h inp
  refine ⟨n, wd, hw, fun sched => ?_⟩
  have hs := (runs_same P sched n inp).trans hm
  refine ⟨hs, ended_empty P sched n inp ?_⟩
  have := congrArg (fun q => q.2.1) hs
  simpa [shown] using this

end Translate

end Counts

end Stilt
