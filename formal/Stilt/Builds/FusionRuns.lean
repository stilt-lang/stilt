import Stilt.Builds.Fusion

/-!
# Fusion, in a program

`fusion_sound`: in any program, the two loops and the one that a build makes of them end alike,
and the one ends only if the two do.
-/

namespace Stilt

namespace Builds

/-- What a call does in a run of `prog` with `n` turns. -/
def callAt {σ : Type} (M : Machine σ) (prog : Prog) :
    Nat → Nat → List Var → List Opd → σ → Out σ
  | 0 => fun _ _ _ s => ⟨.more, s⟩
  | n + 1 => M.callWith prog (M.run prog n)

theorem run_exec {σ : Type} (M : Machine σ) (prog : Prog) (n : Nat) :
    M.run prog n = M.exec (callAt M prog n) n := by
  cases n <;> rfl

theorem exec_flat {c : Code} (hc : c.Flat) (call : Nat → List Var → List Opd → VState → Out VState)
    (n : Nat) : ByValue.machine.exec call n c = flat c := funext (flat_exec hc call n)

theorem fused_flat {l y : Var} {turn A : Code} (hA : A.Flat) (ht : turn.Flat) :
    (A.fused l fun a => .stmt (.set y a) ;; turn).Flat := by
  induction A with
  | skip | br => trivial
  | loop | call => exact hA.elim
  | stmt st =>
    simp only [Code.fused]
    split
    · exact ⟨rfl, ht⟩
    · exact hA
  | seq a b iha ihb | ite _ a b iha ihb => exact ⟨iha hA.1, ihb hA.2⟩
  | block k c ih => exact ih hA

namespace Loops

variable {p : Loops}

theorem Legal.run_before (h : p.Legal) (prog : Prog) (n : Nat) (s : VState) :
    ByValue.machine.run prog n p.before s = p.runBefore n s := by
  have hc : (counted p.i p.n p.t p.kc (.stmt (.get p.y p.l [.var p.i] .proved) ;; p.turn)).Flat :=
    ⟨rfl, ⟨trivial, trivial⟩, ⟨rfl, h.turnFlat⟩, rfl⟩
  rw [run_exec]
  generalize callAt ByValue.machine prog n = call
  simp only [before, producer, consumer, each, Machine.exec, exec_flat h.plain.1,
    exec_flat h.plain.2.1, exec_flat hc]
  unfold runBefore
  change Out.andThen ⟨.next, ByValue.set s p.l (.list [])⟩ _ = _
  rw [Out.andThen_next rfl]
  congr 1
  funext s
  congr 1
  funext s
  change (settle s (if (look s.vars p.l).items.length < 2 ^ 63 then _ else _)).andThen _ = _
  split
  · rfl
  · rfl

theorem Legal.run_after (h : p.Legal) (prog : Prog) (n : Nat) (s : VState) :
    ByValue.machine.run prog n p.after s = p.runAfter n s := by
  rw [run_exec]
  generalize callAt ByValue.machine prog n = call
  simp only [after, Machine.exec, exec_flat h.plain.2.1,
    exec_flat (fused_flat (l := p.l) (y := p.y) h.plain.1 h.turnFlat)]
  rfl

/-- Only the consumer's body leaves the two loops by a jump. -/
theorem Legal.leaves (h : p.Legal) (n : Nat) (s : VState) {k : Label}
    (hk : (p.runBefore n s).how = .leave k) : k ∈ p.turn.jumps := by
  obtain ⟨es, he, _⟩ := h.joined n s _ (.refl _ _)
  unfold runBefore at hk
  generalize hPd : (iter (flat p.make) n (ByValue.set s p.l (.list []))).leaving p.kp = P at *
  by_cases hn : P.how = .next
  · rw [Out.andThen_next hn] at hk
    by_cases hs : (flat p.setup P.state).how = .next
    · rw [Out.andThen_next hs] at hk
      have hl : look (flat p.setup P.state).state.vars p.l = .list es := by
        rw [← (flat_defs h.plain.2.1 P.state).2 _ h.list.2.2.2]; exact he
      split at hk
      · rename_i hlen
        rw [hl] at hlen
        have hc := (h.consumes n hl hlen).1
        generalize iter (flat (counted p.i p.n p.t p.kc _)) n _ = O at *
        obtain ⟨hgo, hstop, _⟩ := hc fun h => by
          rw [leaving_more.2 h] at hk; cases hk
        by_cases hQ : (turns p.y p.turn es (flat p.setup P.state).state).how = .next
        · unfold Out.leaving at hk
          rw [hgo hQ] at hk
          simp at hk
        · have hw := turns_how (y := p.y) h.turnFlat es (flat p.setup P.state).state
          rw [← hstop hQ] at hw
          unfold Out.leaving at hk
          split at hk
          · split at hk
            · cases hk
            · rw [hk] at hw; exact hw
          · rw [hk] at hw; exact hw
      · cases hk
    · rw [Out.andThen_stop hs] at hk
      have := flat_how h.plain.2.1 P.state
      rw [hk, h.exits.2] at this
      cases this
  · rw [Out.andThen_stop hn] at hk
    obtain ⟨⟨_, _, hp⟩, _⟩ := h.panicked (n := n) (s := ByValue.set s p.l (.list []))
      (by rw [hPd, hk]; simp) (by rw [hPd]; exact hn) (by rw [hPd, hk]; simp)
    rw [hPd, hk] at hp
    cases hp

end Loops

/-- **Two loops and the one that a build makes of them end alike** (builds.fusion): in the same way
and at the same panic, holding the same values but for what the loops lose; and the one ends only
if the two do. The two loops must meet no fault, so that each proof on which they rely holds.

Missing from builds.fusion: locks, and which functions a build inlines. -/
theorem fusion_sound {p : Loops} (h : p.Legal) (prog : Prog) (s : VState)
    (hf : ∀ n, (ByValue.machine.run prog n p.before s).how ≠ .fault) :
    (∀ n, (ByValue.machine.run prog n p.before s).how ≠ .more →
      p.Alike (ByValue.machine.run prog n p.before s) (ByValue.machine.run prog n p.after s)) ∧
    ∀ n, (ByValue.machine.run prog n p.after s).how ≠ .more →
      ∃ m, (ByValue.machine.run prog m p.before s).how ≠ .more := by
  simp only [h.run_before, h.run_after] at hf ⊢
  exact ⟨fun n hm => h.alike n s hm (hf n), fun n => h.halts n s⟩

/-- **A proof made before fusion holds after it**: a build removes a check where a proof says that
it can't fail, and fuses the loops afterwards. Where the two loops never meet operands that a
removed check would have rejected, the one never does, although it runs the code after the first
loop before that loop has ended. -/
theorem fusion_never_faults {p : Loops} (h : p.Legal) (prog : Prog) (s : VState)
    (hf : ∀ n, (ByValue.machine.run prog n p.before s).how ≠ .fault) (n : Nat) :
    (ByValue.machine.run prog n p.after s).how ≠ .fault := by
  intro hn
  obtain ⟨hgo, hback⟩ := fusion_sound h prog s hf
  obtain ⟨m, hm⟩ := hback n (by rw [hn]; simp)
  have h₁ := hgo m hm
  have h₂ : (ByValue.machine.run prog m p.after s).how ≠ .more := by rw [h₁.1]; exact hm
  have := run_unique ByValue.machine prog p.after s h₂ (n := m) (m := n) (by rw [hn]; simp)
  exact hf m (by rw [← h₁.1, this, hn])

end Builds

end Stilt
