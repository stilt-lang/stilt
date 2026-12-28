import Stilt.Counts.Values
import Stilt.Operators

/-!
# The operations of a counted memory

What a build does to its memory: a copy counts a reference, a release takes one and frees what it
leaves with none, a new object has one, a write goes in place when its object has one reference
alone and copies the object first otherwise, and a `when` takes the value out of a handle's object
and puts one back.

Each is **strict**: it gives a fault when it meets an object that was freed, and `edit`, the write
in place, gives one when something else holds the object. `Sound` rules both out: each theorem below
says that an operation succeeds and that the memory is sound after it.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap slot?)

/-- Why an operation gives nothing: a panic, of a kind; an operation that the program has on no such
value, which no program that type-checks runs; or a **fault**, which no build may meet. -/
inductive Stop where
  | panic (kind : PanicKind)
  | stuck
  | fault
deriving DecidableEq, Repr

namespace Mem

/-- One reference more to a word. -/
def dup (m : Mem) (w : Word) : Except Stop Mem :=
  match w with
  | .num _ => .ok m
  | .ref a =>
    match m.heap.cell? a with
    | none => .error .fault
    | some _ => .ok { m with heap := Builds.dup m.heap w }

/-- One reference more to each word. -/
def dupAll : List Word → Mem → Except Stop Mem
  | [], m => .ok m
  | w :: ws, m =>
    match m.dup w with
    | .ok m => dupAll ws m
    | .error e => .error e

/-- One reference less to each word of `ws`, and to what the objects that this frees held, for `n`
words. An object that is left referenced is a candidate. -/
def dropN : Nat → Mem → List Word → Except Stop Mem
  | 0, m, _ => .ok m
  | _ + 1, m, [] => .ok m
  | n + 1, m, .num _ :: ws => dropN n m ws
  | n + 1, m, .ref a :: ws =>
    if (m.heap.cell? a).isNone then .error .fault
    else dropN n { m with heap := (Builds.letGo m.heap (.ref a)).1,
                          cands := suspect m.heap m.cands (.ref a) }
      ((Builds.letGo m.heap (.ref a)).2 ++ ws)

/-- One reference less to each word of `ws`. -/
def drop (m : Mem) (ws : List Word) : Except Stop Mem := dropN (ws.length + m.heap.size) m ws

/-- A new node that takes the references `ws`. -/
def node (m : Mem) (ws : List Word) : Mem × Word :=
  ({ m with heap := m.heap ++ [some ⟨1, ws⟩] }, .ref m.heap.length)

/-- A new handle whose value is `w` (shared.std-sync). -/
def share (m : Mem) (w : Word) : Mem × Word :=
  ({ m with heap := m.heap ++ [some ⟨1, [w]⟩], handles := m.handles ++ [m.heap.length] },
    .ref m.heap.length)

/-- What a handle holds, taken out with `w` put in its place, in place and whatever its count: the
start and the end of a `when` (shared.when). -/
def swap (m : Mem) (x w : Word) : Except Stop (Mem × Word) :=
  match x with
  | .num _ => .error .stuck
  | .ref a =>
    match m.heap.cell? a with
    | none => .error .fault
    | some c =>
      if a ∈ m.handles then
        .ok ({ m with heap := m.heap.write a (some { c with items := [w] }) },
          c.items.getD 0 default)
      else .error .stuck

/-- The test of a write: the object as it is when its count is 1, and otherwise a copy of it, whose
elements have a reference more each, in place of this reference to it. -/
def own (m : Mem) (x : Word) : Except Stop (Mem × Word) :=
  match x with
  | .num _ => .error .stuck
  | .ref a =>
    match m.heap.cell? a with
    | none => .error .fault
    | some c =>
      if a ∈ m.handles then .error .stuck
      else if c.rc = 1 then .ok (m, x)
      else
        match dupAll c.items m with
        | .error e => .error e
        | .ok m₁ =>
          match (m₁.node c.items).1.drop [x] with
          | .error e => .error e
          | .ok m₂ => .ok (m₂, (m₁.node c.items).2)

/-- A write in place: `f` gives what the object holds from now on, and what it holds no more,
which is released. Something else that holds the object would see it, so that is a fault. -/
def edit (m : Mem) (x : Word) (f : List Word → List Word × List Word) : Except Stop Mem :=
  match x with
  | .num _ => .error .stuck
  | .ref a =>
    match m.heap.cell? a with
    | none => .error .fault
    | some c =>
      if c.rc = 1 then
        { m with heap := m.heap.write a (some ⟨1, (f c.items).1⟩) }.drop (f c.items).2
      else .error .fault

/-- A new node of the words `ws`, in the place of what `x` was: in the memory of its object when
nothing else holds it, and in a new object otherwise, with `x` released
(values.consumed-parameters). -/
def rebuild (m : Mem) (x : Word) (ws : List Word) : Except Stop (Mem × Word) :=
  let other := match (m.node ws).1.drop [x] with
    | .ok m' => .ok (m', (m.node ws).2)
    | .error e => .error e
  match x with
  | .num _ => other
  | .ref a =>
    match m.heap.cell? a with
    | none => .error .fault
    | some c =>
      if c.rc = 1 ∧ a ∉ m.handles then
        match m.edit x fun old => (ws, old) with
        | .ok m' => .ok (m', x)
        | .error e => .error e
      else other

/-- What a node holds. -/
def items (m : Mem) (x : Word) : Except Stop (List Word) :=
  match x with
  | .num _ => .error .stuck
  | .ref a =>
    match m.heap.cell? a with
    | none => .error .fault
    | some c => if a ∈ m.handles then .error .stuck else .ok c.items

/-- A collection of cycles, which leaves no candidate. -/
def collect (m : Mem) : Mem := { m with heap := collected m.heap m.cands, cands := [] }

end Mem

variable {m : Mem} {σ : List Val} {ps rs is : List Pair} {w x : Word} {v : Val} {vs : List Val}
  {a k : Nat}

/-- A step after which every word stands for what it did. -/
def Carries (m m' : Mem) : Prop :=
  ∀ w v, Stands m.heap m.handles w v → Stands m'.heap m'.handles w v

theorem Carries.trans {m₁ m₂ m₃ : Mem} (c : Carries m₁ m₂) (d : Carries m₂ m₃) : Carries m₁ m₃ :=
  fun w v h => d w v (c w v h)

/-! ## Copies -/

theorem dup_back {h : Heap} {b : Nat} {c' : Cell} (hc : (Builds.dup h w).cell? b = some c') :
    ∃ c, h.cell? b = some c ∧ c'.items = c.items ∧ (c'.rc = 0 → c.rc = 0) := by
  cases w with
  | num n => exact ⟨c', hc, rfl, id⟩
  | ref a =>
    rcases Builds.dup_ref h a with he | ⟨c, hca, _, he⟩
    · rw [he] at hc; exact ⟨c', hc, rfl, id⟩
    · rw [he] at hc
      by_cases hb : b = a
      · subst hb
        rw [Heap.cell?_write_same hca] at hc; cases hc
        exact ⟨c, hca, rfl, fun h0 => by simp at h0⟩
      · rw [Heap.cell?_write_ne hb] at hc; exact ⟨c', hc, rfl, id⟩

/-- **A copy counts a reference**, and changes what no word stands for. -/
theorem Sound.dup (s : Sound m σ ps) (hw : Stands m.heap m.handles w v) :
    ∃ m', m.dup w = .ok m' ∧ Sound m' σ ((w, v) :: ps) ∧ Carries m m' := by
  have hlive : ∀ a, w = .ref a → Live m.heap a := fun a he => (he ▸ hw).live
  refine ⟨{ m with heap := Builds.dup m.heap w }, ?_, ?_⟩
  · cases w with
    | num n => rfl
    | ref a => obtain ⟨c, hc⟩ := hlive a rfl; simp [Mem.dup, hc]
  have cell : ∀ a c, m.heap.cell? a = some c →
      ∃ c', (Builds.dup m.heap w).cell? a = some c' ∧ c'.items = c.items :=
    fun a c hc => Builds.dup_cell? hc
  have carry : ∀ {w' v'}, Stands m.heap m.handles w' v' →
      Stands (Builds.dup m.heap w) m.handles w' v' := fun hs =>
    hs.mono (fun _ _ => id) (fun _ hm => .inl hm) (fun a c _ hc => cell a c hc)
      fun a _ ⟨c, hc⟩ => (cell a c hc).imp fun _ h => h.1
  refine ⟨?_, fun _ _ => carry⟩
  have r := s.right.dup hlive
  exact {
    right := r
    suspected := s.suspected.step (fun _ => id)
      (fun x hx => .inr (.inl (.root (hx.elim (fun hm => .inl (List.mem_cons_of_mem _ hm))
        fun hc => absurd hc (s.counted x)))))
      (fun x y ⟨c, hc, hm⟩ => .inl <| by
        obtain ⟨c', hc', hi⟩ := cell x c hc
        exact ⟨c', hc', hi ▸ hm⟩)
      fun x ⟨c', hc'⟩ => .inl ((dup_back hc').imp fun _ h => h.1)
    counted := fun a ⟨c', hc', h0⟩ => by
      obtain ⟨c, hc, _, hz⟩ := dup_back hc'
      exact s.counted a ⟨c, hc, hz h0⟩
    stands := fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact carry hw
      · exact carry (s.stands p hp)
    nodup := s.nodup
    made := fun a ha => by simpa using s.made a ha
    size := s.size
    shared := fun k a c' hk hc' => by
      obtain ⟨c, hc, hi, _⟩ := dup_back hc'
      obtain ⟨w', hw', hs⟩ := s.shared k a c hk hc
      exact ⟨w', hi.trans hw', carry hs⟩
    nodes := fun a ⟨c', hc'⟩ => by
      obtain ⟨c, hc, _⟩ := dup_back hc'
      obtain ⟨v', hv'⟩ := s.nodes a ⟨c, hc⟩
      exact ⟨v', carry hv'⟩ }

theorem Sound.dupAll (is : List Pair) : ∀ {m : Mem} {ps : List Pair}, Sound m σ ps →
    (∀ p ∈ is, Stands m.heap m.handles p.1 p.2) →
    ∃ m', Mem.dupAll (words is) m = .ok m' ∧ Sound m' σ (is ++ ps) ∧ Carries m m' := by
  induction is with
  | nil => exact fun s _ => ⟨_, rfl, s, fun _ _ => id⟩
  | cons p is ih =>
    intro m ps s hs
    obtain ⟨m₁, h₁, s₁, c₁⟩ := s.dup (hs p List.mem_cons_self)
    obtain ⟨m₂, h₂, s₂, c₂⟩ := ih s₁ fun q hq => c₁ _ _ (hs q (List.mem_cons_of_mem _ hq))
    refine ⟨m₂, ?_, s₂.perm List.perm_middle, c₁.trans c₂⟩
    simp only [List.map_cons, Mem.dupAll, h₁]
    exact h₂

/-! ## Releases and collections -/

/-- A step that frees objects and leaves the others as they were keeps the memory sound. -/
theorem Sound.shrinks {h' : Heap} {C : List Nat} (s : Sound m σ (rs ++ ps))
    (r : Right h' (words ps)) (sh : Shrinks m.heap h') (hC : Suspected h' (words ps) C)
    (hno : ∀ a, ¬ Constant h' a) (hlen : h'.length = m.heap.length) :
    Sound ⟨h', m.handles, C⟩ σ ps where
  right := r
  suspected := hC
  counted := hno
  stands p hp := (s.stands p (List.mem_append_right _ hp)).shrinks sh r fun a ha =>
    r.held a (ha ▸ mem_words hp)
  nodup := s.nodup
  made a ha := by simpa [hlen] using s.made a ha
  size := s.size
  shared k a c' hk hc' := by
    obtain ⟨c, hc, hi⟩ := sh.back a c' hc'
    obtain ⟨w, hw, hs⟩ := s.shared k a c hk hc
    refine ⟨w, hi.trans hw, hs.shrinks sh r fun b hb => ?_⟩
    exact r.items a b ⟨c', hc', by rw [hi, hw, hb]; exact List.mem_cons_self⟩
  nodes a hl := by
    obtain ⟨v, hv⟩ := s.nodes a (sh.live hl)
    exact ⟨v, hv.shrinks sh r fun b hb => by cases hb; exact hl⟩

theorem letGo_length (h : Heap) (w : Word) : (Builds.letGo h w).1.length = h.length := by
  cases w with
  | num n => rfl
  | ref a =>
    simp only [Builds.letGo]
    split
    · rfl
    · split
      · rfl
      · split <;> simp

/-- **A release succeeds**: it meets no object that was freed. -/
theorem Sound.drop (s : Sound m σ (rs ++ ps)) :
    ∃ m', m.drop (words rs) = .ok m' ∧ Sound m' σ ps ∧ m'.handles = m.handles ∧
      Shrinks m.heap m'.heap := by
  suffices H : ∀ (n : Nat) (m' : Mem) (ws : List Word), ws.length + m'.heap.size ≤ n →
      Right m'.heap (ws ++ words ps) → Suspected m'.heap (ws ++ words ps) m'.cands →
      (∀ a, ¬ Constant m'.heap a) → Shrinks m.heap m'.heap → m'.heap.length = m.heap.length →
      m'.handles = m.handles →
      ∃ m'', Mem.dropN n m' ws = .ok m'' ∧ Sound m'' σ ps ∧ m''.handles = m.handles ∧
        Shrinks m.heap m''.heap by
    have hr := s.right
    have hs := s.suspected
    rw [words, List.map_append] at hr hs
    exact H _ m _ (Nat.le_refl _) hr hs s.counted (.refl _) rfl rfl
  have done : ∀ m' : Mem, Right m'.heap (words ps) → Suspected m'.heap (words ps) m'.cands →
      (∀ a, ¬ Constant m'.heap a) → Shrinks m.heap m'.heap → m'.heap.length = m.heap.length →
      m'.handles = m.handles → Sound m' σ ps := fun m' r hs hno sh hlen hh => by
    have := s.shrinks r sh hs hno hlen
    rwa [← hh] at this
  intro n
  induction n with
  | zero =>
    intro m' ws hn r hs hno sh hlen hh
    obtain rfl := List.length_eq_zero_iff.1 (show ws.length = 0 by omega)
    exact ⟨m', rfl, done m' r hs hno sh hlen hh, hh, sh⟩
  | succ n ih =>
    intro m' ws hn r hs hno sh hlen hh
    match ws with
    | [] => exact ⟨m', rfl, done m' r hs hno sh hlen hh, hh, sh⟩
    | .num k :: ws =>
      obtain ⟨r', _⟩ := r.letGo
      exact ih m' ws (by simp at hn; omega) r' (hs.letGo r) hno sh hlen hh
    | .ref b :: ws =>
      obtain ⟨c, hc⟩ := r.held b List.mem_cons_self
      obtain ⟨r', sh'⟩ := r.letGo
      have hsz := Builds.letGo_size m'.heap (.ref b)
      simp only [Mem.dropN, hc, Option.isNone_some, Bool.false_eq_true, ite_false]
      exact ih _ _ (by simp only [List.length_append, List.length_cons] at hn ⊢; omega)
        (by rw [List.append_assoc]; exact r') (by rw [List.append_assoc]; exact hs.letGo r)
        (letGo_counted hno) (sh.trans sh') ((letGo_length _ _).trans hlen) hh

/-- **A collection keeps the memory sound**, whenever it runs. -/
theorem Sound.collect (s : Sound m σ ps) : Sound m.collect σ ps := by
  obtain ⟨r, sh⟩ := s.right.collected m.cands
  refine Sound.shrinks (rs := []) s r sh (fun a hl => .inl (s.right.collected_all s.suspected hl))
    (fun a ⟨c', hc', h0⟩ => ?_) (by simp [collected, without])
  rw [collected, without_cell?] at hc'
  split at hc'
  · cases hc'
  · rename_i hn
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hc'
    have := s.right.collected_counted hc (fun hz => s.counted a ⟨c, hc, hz⟩) hn
    simp only at h0
    omega

end Counts

end Stilt
