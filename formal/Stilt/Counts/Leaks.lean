import Stilt.Counts.Right

/-!
# Only cycles leak

Counts that are right free every object that nothing reaches, unless a cycle keeps it: an object
that is still there, and that the program doesn't reach, is on a cycle that the program doesn't
reach, or one leads to it (`Right.leak`). So a program whose heap has no cycle leaves nothing when
it ends but its constants (`Right.ended`), and the collection of cycles has the rest to free
(`Stilt.Counts.Collect`).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap)

variable {h : Heap} {ws : List Word} {a b : Nat}

/-- An object that is there and that the program doesn't reach has another before it, which the
program doesn't reach either. -/
theorem Right.before (r : Right h ws) (hl : Live h a) (hn : ¬ Reached h ws a) :
    ∃ b, Edge h b a ∧ Live h b ∧ ¬ Reached h ws b := by
  obtain ⟨c, hc⟩ := hl
  have h0 : c.rc ≠ 0 := fun h0 => hn (.root (.inr ⟨c, hc, h0⟩))
  have hw : .ref a ∉ ws := fun hm => hn (.root (.inl hm))
  have hp : 0 < h.refs a := by
    have := r.counts a c hc
    have := List.count_eq_zero.2 hw
    omega
  obtain ⟨b, e⟩ := refs_pos.1 hp
  exact ⟨b, e, e.live, fun hr => hn (hr.path e.path)⟩

/-- **What isn't freed once nothing reaches it is on a cycle, or a cycle leads to it**, and the
program reaches nothing of the cycle. -/
theorem Right.leak (r : Right h ws) (hl : Live h a) (hn : ¬ Reached h ws a) :
    ∃ b, Chain h b b ∧ ¬ Reached h ws b ∧ Path h b a := by
  refine Classical.byContradiction fun hno => ?_
  -- Among the objects that lead to it, none on a cycle, one has none before it.
  obtain ⟨m, ⟨hlm, hnm, pm⟩, hleast⟩ := exists_least (r := Chain h)
    (fun p q => p.trans q) h.length (fun x => Live h x ∧ ¬ Reached h ws x ∧ Path h x a)
    (fun _ hx => hx.1.lt) (fun x hx hc => hno ⟨x, hc, hx.2.1, hx.2.2⟩) ⟨a, hl, hn, .refl⟩
  obtain ⟨b, e, hlb, hnb⟩ := r.before hlm hnm
  exact hleast b ⟨hlb, hnb, e.path.trans pm⟩ e.chain

/-- **A program without cycles frees all it made by the time it ends**: when it holds nothing any
more, only its constants are left, and what they reach (cycles.freeing). -/
theorem Right.ended (r : Right h []) (hno : ∀ b, ¬ Chain h b b) (hl : Live h a) :
    ∃ b, Constant h b ∧ Path h b a := by
  by_cases hr : Reached h [] a
  · obtain ⟨b, hb | hb, p⟩ := hr
    · cases hb
    · exact ⟨b, hb, p⟩
  · obtain ⟨b, hc, _⟩ := r.leak hl hr
    exact absurd hc (hno b)

end Counts

end Stilt
