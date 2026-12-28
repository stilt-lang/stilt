import Stilt.Coverage.Read
import Stilt.Coverage.Witness

/-!
# The integers that a pattern names

`Pattern.ints` lists the integer literals of a pattern as written, and `read_ints` proves that the
algorithm meets no other in what it reads. So a condition on how many integers a `match` names is
one on its text (`Stilt.Coverage.Arms`).
-/

namespace Stilt.Coverage

mutual

/-- The integer literals of a pattern, but not those of its constants. -/
def _root_.Stilt.Pattern.ints : Pattern → List Int
  | .int n => [n]
  | .tuple ps | .variant _ _ ps | .list ps _ => patternsInts ps
  | .record _ fps => fieldPatternsInts fps
  | .or p q => p.ints ++ q.ints
  | _ => []

def patternsInts : List Pattern → List Int
  | [] => []
  | p :: ps => p.ints ++ patternsInts ps

def fieldPatternsInts : List (Name × Pattern) → List Int
  | [] => []
  | (_, p) :: fps => p.ints ++ fieldPatternsInts fps

end

theorem mem_patsInts_map {names : List Name} {g : Name → Pat} {n : Int}
    (h : n ∈ patsInts (names.map g)) : ∃ f ∈ names, n ∈ (g f).ints := by
  induction names with
  | nil => exact nomatch h
  | cons f names ih =>
    simp only [List.map_cons, patsInts, List.mem_append] at h
    rcases h with h | h
    · exact ⟨f, List.mem_cons_self, h⟩
    · obtain ⟨g, hg, h⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, h⟩

mutual

/-- The integers that the pattern read names are literals of the pattern. -/
theorem read_ints (D : Decls) (m : Bool) : ∀ (p : Pattern) (τ : Ty), ∀ n ∈ (read D m τ p).ints, n ∈ p.ints
  | .wild, _, _, h | .bind _, _, _, h | .const _ _, _, _, h | .bool _, _, _, h | .str _, _, _, h
  | .unit, _, _, h => by simp [read, Pat.ints, patsInts] at h
  | .int _, _, _, h => by simpa [read, Pat.ints, patsInts, Pattern.ints] using h
  | .tuple ps, _, n, h | .variant _ _ ps, _, n, h | .list ps .exact, _, n, h
  | .list ps .any, _, n, h | .list ps (.bind _), _, n, h => by
    simp only [read, Pat.ints] at h
    exact readAll_ints D m ps _ n h
  | .record R fps, τ, n, h => by
    simp only [read] at h
    split at h
    · obtain ⟨f, -, h⟩ := mem_patsInts_map h
      cases hl : (readFields D m _ fps).lookup f with
      | none => rw [hl] at h; exact nomatch h
      | some q => rw [hl] at h; exact readFields_ints D m fps _ _ (mem_of_lookup hl) n h
    · exact nomatch h
  | .or p q, τ, n, h => by
    simp only [read] at h
    rcases anyOf_cases D m τ (read D m τ p) (read D m τ q) with he | he <;> rw [he] at h
    · exact nomatch h
    · simp only [Pat.ints, List.mem_append, Pattern.ints] at h ⊢
      exact h.imp (read_ints D m p τ n) (read_ints D m q τ n)

theorem readAll_ints (D : Decls) (m : Bool) : ∀ (ps : List Pattern) (τs : List Ty),
    ∀ n ∈ patsInts (readAll D m τs ps), n ∈ patternsInts ps
  | [], [], _, h | [], _ :: _, _, h | _ :: _, [], _, h => by simp [readAll, patsInts] at h
  | p :: ps, τ :: τs, n, h => by
    simp only [readAll, patsInts, List.mem_append, patternsInts] at h ⊢
    exact h.imp (read_ints D m p τ n) (readAll_ints D m ps τs n)

theorem readFields_ints (D : Decls) (m : Bool) : ∀ (fps : List (Name × Pattern)) (types : List (Name × Ty)),
    ∀ fq ∈ readFields D m types fps, ∀ n ∈ fq.2.ints, n ∈ fieldPatternsInts fps
  | [], _, _, h, _, _ => nomatch h
  | (f, p) :: fps, types, fq, h, n, hn => by
    simp only [readFields, List.mem_cons, fieldPatternsInts, List.mem_append] at h ⊢
    rcases h with rfl | h
    · exact .inl (read_ints D m p _ n hn)
    · exact .inr (readFields_ints D m fps types fq h n hn)

end

end Stilt.Coverage
