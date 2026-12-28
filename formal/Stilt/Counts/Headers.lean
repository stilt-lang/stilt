import Stilt.Counts.Headers.Steps

/-!
# Headers kept in variables change nothing

`run_known`: code that keeps the headers of its lists in variables gives what code that keeps none
gives, for any analysis that fits (`Build.Fits`) and any right test of a write. The proof keeps two
facts at each step: a pointer leads only where its origin says, and each header that the build
knows is that of the list that is there now.

`exec_places`: a statement changes no place but those that the origin of the pointer it writes
through has. An optimization that asks which places a loop writes, as fusion does, needs the same.
-/

namespace Stilt

namespace Counts

namespace Headers

variable {B : Build} {m m' : Mem} {h h' : Vars} {k : Known} {i : Move}

/-- **A build that keeps headers in variables gives what one that keeps none gives**, for any
analysis that fits, any right test of a write and any number of steps (builds.same-meaning, for
this optimization). -/
theorem run_known {code : List Move} {know : Nat → Known} (hB : B.Sound)
    (hf : B.Fits code know) : ∀ (n pc : Nat) {m : Mem} {h : Vars} (h₀ : Vars),
    Right B (know pc) m h →
      B.run code know n pc m h = B.run code (fun _ => {}) n pc m h₀
  | 0, _, _, _, _, _ => rfl
  | n + 1, pc, m, h, h₀, r => by
    simp only [Build.run]
    cases hi : code[pc]? with
    | none => rfl
    | some i =>
      simp only
      cases ht : Build.next i m pc with
      | none => rfl
      | some to =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        obtain ⟨he, hr⟩ := exec_known hB r h₀ (hf.origins i (List.mem_of_getElem? hi))
        have hto : to ∈ Build.targets i pc := by
          cases i with
          | branch y l =>
            obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.1 ht
            cases ha
            simp only [Build.targets]
            split <;> simp
          | _ => cases ht; simp [Build.targets]
        cases h₁ : B.exec (know pc) i m h with
        | none =>
          cases h₂ : B.exec {} i m h₀ with
          | none => rfl
          | some q => rw [h₁, h₂] at he; cases he
        | some q =>
          cases h₂ : B.exec {} i m h₀ with
          | none => rw [h₁, h₂] at he; cases he
          | some q' =>
            rw [h₁, h₂] at he
            simp only [Option.map_some, Option.some.injEq] at he
            simp only [Option.bind_some]
            obtain ⟨hh, hc⟩ := hf.flows pc i hi to hto
            rw [← he]
            exact run_known hB hf n to q'.2 ((hr q.1 q.2 h₁).less hh hc)

/-! ## Which places a statement changes -/

theorem Mem.write_places {l : Loc} {v : Datum} (hw : m.write l v = some m') (q : Nat)
    (hq : l ≠ .place q) : m'.places q = m.places q := by
  cases l with
  | place p =>
    simp only [Mem.write, Option.some.injEq] at hw
    subst hw; exact put_ne _ _ fun he => hq (he ▸ rfl)
  | elem a i =>
    obtain ⟨xs, _, hw⟩ := Option.bind_eq_some_iff.1 hw
    split at hw
    · cases hw; rfl
    · cases hw

theorem own_places {x : Nat} {hd : Nat × Nat} (ho : B.own k m h x = some (m', hd)) (q : Nat)
    (hq : m'.places q ≠ m.places q) : m.regs x = .ptr (.place q) := by
  obtain ⟨l, hx, ho⟩ := Option.bind_eq_some_iff.1 ho
  rw [ptr_eq hx]
  split at ho
  · obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.1 ho
    cases ho; exact absurd rfl hq
  · obtain ⟨m₁, hc, ho⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.1 ho
    cases ho
    unfold Mem.copyAt at hc
    split at hc
    · split at hc
      · by_cases hl : l = .place q
        · rw [hl]
        · exact absurd (Mem.write_places hc q hl) hq
      · cases hc
    · cases hc

/-- The register that a statement writes memory through. -/
def Move.through : Move → Option Nat
  | .store x _ | .slot _ x _ | .push x _ => some x
  | _ => none

/-- **A statement changes no place but those that the origin of the pointer it writes through
has.** So what a loop may write is what the origins of its writes have, every word of a value among
them when a pointer may lead to any (builds.fusion). -/
theorem exec_places (r : Right B k m h) (he : B.exec k i m h = some (m', h')) (q : Nat)
    (hq : m'.places q ≠ m.places q) :
    ∃ x, i.through = some x ∧ (B.org x).has B.first (.place q) = true := by
  have leads : ∀ {x}, m.regs x = .ptr (.place q) → (B.org x).has B.first (.place q) = true :=
    fun hx => r.leads _ _ hx
  cases i with
  | store x y =>
    refine ⟨x, rfl, leads ?_⟩
    obtain ⟨l, hx, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨v, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨m₁, hw, he⟩ := Option.bind_eq_some_iff.1 he
    cases he
    rw [ptr_eq hx]
    by_cases hl : l = .place q
    · rw [hl]
    · exact absurd (Mem.write_places hw q hl) hq
  | slot d x y =>
    refine ⟨x, rfl, leads ?_⟩
    obtain ⟨n, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨⟨m₁, hd⟩, ho, he⟩ := Option.bind_eq_some_iff.1 he
    simp only at he
    split at he
    · cases he; exact own_places ho q hq
    · cases he
  | push x y =>
    refine ⟨x, rfl, leads ?_⟩
    obtain ⟨n, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨⟨m₁, hd⟩, ho, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨xs, _, he⟩ := Option.bind_eq_some_iff.1 he
    cases he; exact own_places ho q hq
  | num d n => cases he; exact absurd rfl hq
  | copy d y => cases he; exact absurd rfl hq
  | addr d p => cases he; exact absurd rfl hq
  | jump l => cases he; exact absurd rfl hq
  | branch y l => cases he; exact absurd rfl hq
  | add d y z =>
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    cases he; exact absurd rfl hq
  | field d x n =>
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    cases he; exact absurd rfl hq
  | index d x y =>
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    cases he; exact absurd rfl hq
  | load d x =>
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    cases he; exact absurd rfl hq
  | get d y z =>
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
    split at he
    · obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.1 he
      cases he; exact absurd rfl hq
    · cases he

end Headers

end Counts

end Stilt
