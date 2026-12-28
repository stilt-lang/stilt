import Stilt.Builds.RuntimeDrop

/-!
# The steps of a release by layouts

`Threaded.lean` frees every object in one loop. A release build's `lt_release` takes to its loop
only the program's own data objects, and leaves the others to the runtime while objects wait: a
list, a string, an object that threads share, and one too large for its layout word
(`compiler/stilt-codegen-c/src/releases.h`). Of an object that it frees, it releases the fields
that the object's layout names, and passes over the others.

Four facts about an object are its address's alone (`Kinds`):

* `mine`: it is a data object of the program's, which one thread reaches;
* `shared`: threads share it, so that only the runtime may count it;
* `large`: its layout word doesn't name its fields;
* `layout`: which fields may hold an object.

Here are the loop and what each of its steps keeps. `Freed.lean` puts them together.
-/

namespace Stilt

namespace Builds

/-! ## The loop -/

/-- `lt_let_go`: one reference less to a word that a field held. The first test is
`lt_is_last_data`, the second the bit that threads share. -/
def letGoBy (mine shared : Nat → Bool) (m : Memory) (next : Option Nat) :
    Word → Option (Memory × Option Nat)
  | .num _ => some (m, next)
  | .ref a =>
    match m[a]? with
    | some (.live c) =>
      if mine a = true ∧ c.rc = 1 then some (m.set a (.dead next c.items), some a)
      else if shared a = true ∨ c.rc = 1 then some (runtimeDrop m a, next)
      else if c.rc = 0 then some (m, next)
      else some (m.set a (.live { c with rc := c.rc - 1 }), next)
    | _ => none

def letGoAll (mine shared : Nat → Bool) (m : Memory) (next : Option Nat) :
    List Word → Option (Memory × Option Nat)
  | [] => some (m, next)
  | w :: ws => (letGoBy mine shared m next w).bind fun r => letGoAll mine shared r.1 r.2 ws

/-- The fields that a layout names. -/
def named : List Bool → List Word → List Word
  | true :: bs, w :: ws => w :: named bs ws
  | false :: bs, _ :: ws => named bs ws
  | _, _ => []

/-- A layout names every field that holds an object. -/
def Names (bits : List Bool) (ws : List Word) : Prop :=
  ∀ (i : Nat) a, ws[i]? = some (.ref a) → bits[i]? = some true

/-- What a program's objects are, by their addresses. -/
structure Kinds where
  mine : Nat → Bool
  shared : Nat → Bool
  large : Nat → Bool
  layout : Nat → List Bool

/-- A turn of `lt_release`, at an object that waited with the elements `items`. A large one goes to
the runtime with a count of 1 again, and the fields of any other are released by its layout. -/
def turn (k : Kinds) (m : Memory) (next : Option Nat) (o : Nat) (items : List Word) :
    Option (Memory × Option Nat) :=
  if k.large o then some (runtimeDrop (m.set o (.live ⟨1, items⟩)) o, next)
  else (letGoAll k.mine k.shared m next (named (k.layout o) items)).bind fun r =>
    (bury r.1 o).map fun m' => (m', r.2)

def freed (k : Kinds) : Nat → Memory → Option Nat → Option Memory
  | _, m, none => some m
  | 0, _, some _ => none
  | n + 1, m, some o =>
    match m[o]? with
    | some (.dead next items) => (turn k m next o items).bind fun r => freed k n r.1 r.2
    | _ => none

/-- `lt_release(w)`. -/
def releaseBy (k : Kinds) (m : Memory) (w : Word) : Option Memory :=
  (letGoBy k.mine k.shared m none w).bind fun r => freed k m.length r.1 r.2

theorem skip_nums {ws : List Word} (hw : ∀ w ∈ ws, ∃ n, w = Word.num n) (h : Heap)
    (rest : List Word) : release h (ws ++ rest) = release h rest := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨n, rfl⟩ := hw w List.mem_cons_self
    rw [List.cons_append, release_num]
    exact ih fun x hx => hw x (List.mem_cons_of_mem _ hx)

theorem Names.num {bits : List Bool} {ws : List Word} (hn : Names bits ws) {i : Nat} {w : Word}
    (hw : ws[i]? = some w) (hb : bits[i]? ≠ some true) : ∃ n, w = .num n := by
  cases w with
  | num n => exact ⟨n, rfl⟩
  | ref a => exact absurd (hn i a hw) hb

theorem Names.tail {b : Bool} {bits : List Bool} {w : Word} {ws : List Word}
    (hn : Names (b :: bits) (w :: ws)) : Names bits ws := fun i a hi => by
  simpa using hn (i + 1) a (by simpa using hi)

/-- **Releasing the fields that a layout names is releasing them all**, when it names every field
that holds an object. -/
theorem named_release {bits : List Bool} {ws : List Word} (hn : Names bits ws) (h : Heap)
    (rest : List Word) : release h (named bits ws ++ rest) = release h (ws ++ rest) := by
  induction bits generalizing ws h rest with
  | nil =>
    rw [show named [] ws = [] by cases ws <;> rfl, List.nil_append]
    refine (skip_nums (fun w hw => ?_) h rest).symm
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hw
    exact hn.num hi (by simp)
  | cons b bits ih =>
    cases ws with
    | nil => cases b <;> rfl
    | cons w ws =>
      cases b with
      | true =>
        rw [named, List.cons_append, List.cons_append, release_cons, release_cons,
          release_perm (List.perm_append_comm_assoc _ (named bits ws) _), ih hn.tail,
          release_perm (List.perm_append_comm_assoc _ ws _)]
      | false =>
        obtain ⟨n, rfl⟩ := hn.num (i := 0) rfl (by simp)
        rw [named, List.cons_append, release_num]
        exact ih hn.tail h rest

/-- The words that a layout names stand for their values. -/
theorem named_good {h : Heap} {bits : List Bool} {ws : List Word} {us : List Val} {ps : List Pair}
    (hn : Names bits ws) (hl : ws.length = us.length) (g : Good h (ws.zip us ++ ps)) :
    ∃ us', (named bits ws).length = us'.length ∧ Good h ((named bits ws).zip us' ++ ps) := by
  have none : ∀ {ws : List Word} {us : List Val} {ps : List Pair},
      (∀ w ∈ ws, ∃ n, w = Word.num n) → Good h (ws.zip us ++ ps) → Good h ps := by
    intro ws
    induction ws with
    | nil => intro us ps _ g; simpa using g
    | cons w ws ih =>
      intro us ps hw g
      cases us with
      | nil => simpa using g
      | cons u us =>
        obtain ⟨n, rfl⟩ := hw w List.mem_cons_self
        exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (Good.dropNum g)
  induction bits generalizing ws us ps with
  | nil =>
    refine ⟨[], by cases ws <;> rfl, ?_⟩
    rw [show named [] ws = [] by cases ws <;> rfl]
    refine none (fun w hw => ?_) g
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hw
    exact hn.num hi (by simp)
  | cons b bits ih =>
    cases ws with
    | nil => exact ⟨[], by cases b <;> rfl, by cases b <;> simpa [named] using g⟩
    | cons w ws =>
      cases us with
      | nil => simp at hl
      | cons u us =>
        cases b with
        | true =>
          obtain ⟨us', h1, h2⟩ := ih hn.tail (by simpa using hl)
            (g.perm (qs := ws.zip us ++ (w, u) :: ps) List.perm_middle.symm)
          exact ⟨u :: us', by simpa [named] using h1, h2.perm List.perm_middle⟩
        | false =>
          obtain ⟨n, rfl⟩ := hn.num (i := 0) rfl (by simp)
          exact ih hn.tail (by simpa using hl) (Good.dropNum g)

/-! ## Each step keeps what the loop needs -/

/-- What the object at `a` holds, or held when it was freed. -/
def HasFields (m : Memory) (a : Nat) (items : List Word) : Prop :=
  (∃ c, m[a]? = some (.live c) ∧ c.items = items) ∨ ∃ l, m[a]? = some (.dead l items)

/-- No object holds what it didn't. -/
def Shrinks (m m' : Memory) : Prop := ∀ a items, HasFields m' a items → HasFields m a items

theorem Shrinks.trans {m₁ m₂ m₃ : Memory} (h : Shrinks m₁ m₂) (h' : Shrinks m₂ m₃) :
    Shrinks m₁ m₃ := fun a items hh => h a items (h' a items hh)

theorem Shrinks.set {m : Memory} {a : Nat} {c : Cell} {b : Block} (ha : m[a]? = some (.live c))
    (hb : (∃ c', b = .live c' ∧ c'.items = c.items) ∨ ∃ l, b = .dead l c.items) :
    Shrinks m (m.set a b) := by
  intro i items hh
  by_cases he : a = i
  · subst he
    unfold HasFields at hh
    rw [set_same ha] at hh
    refine .inl ⟨c, ha, ?_⟩
    rcases hb with ⟨c', rfl, hc⟩ | ⟨l, rfl⟩ <;> rcases hh with ⟨_, h, h'⟩ | ⟨_, h⟩ <;> cases h
    · exact hc.symm.trans h'
    · rfl
  · unfold HasFields at hh ⊢
    rwa [set_other he] at hh

theorem Shrinks.runtime (m : Memory) (a : Nat) : Shrinks m (runtimeDrop m a) := by
  intro i items hh
  rcases hh with ⟨c', h, rfl⟩ | ⟨l, h⟩
  · have hc : (Memory.heap (runtimeDrop m a)).cell? i = some c' := by
      rw [Memory.cell?_heap, h]; rfl
    rw [runtimeDrop_heap] at hc
    obtain ⟨c, hc, he⟩ := (release_leaves _ _).2 hc
    exact .inl ⟨c, Memory.of_live hc, he.symm⟩
  · exact .inr ⟨l, (runtimeDrop_dead m a i l items).1 h⟩

theorem unhold_shrinks {m m' : Memory} {next next' : Option Nat} {w : Word}
    (h : unhold m next w = some (m', next')) : Shrinks m m' := by
  cases w with
  | num n => cases h; exact fun _ _ => id
  | ref a =>
    unfold unhold at h
    dsimp only at h
    split at h
    · rename_i c ha
      split at h
      · cases h; exact fun _ _ => id
      · split at h <;> cases h
        · exact .set ha (.inr ⟨_, rfl⟩)
        · exact .set ha (.inl ⟨_, rfl, rfl⟩)
    · cases h

/-- **One reference less to a word**, whichever way its object goes: what is left to release
gives the heap that releasing the word with the rest gives. -/
theorem Waiting.letGoBy {mine shared : Nat → Bool} {m : Memory} {next : Option Nat}
    {os as : List Nat} {ws : List Word} {w : Word} {v : Val} {vs : List Val} {ps : List Pair}
    (hw : Waiting m next os as ws) (hl : ws.length = vs.length)
    (g : Good m.heap ((w, v) :: (ws.zip vs ++ ps))) : ∃ m' next' as' ws' vs',
      Builds.letGoBy mine shared m next w = some (m', next') ∧ ws'.length = vs'.length ∧
        Waiting m' next' os as' ws' ∧ Good m'.heap (ws'.zip vs' ++ ps) ∧
        release m.heap (w :: ws) = release m'.heap ws' ∧ (∀ o ∈ os, m'[o]? = m[o]?) ∧
        m'.busy ≤ m.busy ∧ Shrinks m m' := by
  -- The object waits, or its count changes, as in the loop that frees every object.
  have same : Builds.letGoBy mine shared m next w = Builds.unhold m next w → ∃ m' next' as' ws' vs',
      Builds.letGoBy mine shared m next w = some (m', next') ∧ ws'.length = vs'.length ∧
        Waiting m' next' os as' ws' ∧ Good m'.heap (ws'.zip vs' ++ ps) ∧
        release m.heap (w :: ws) = release m'.heap ws' ∧ (∀ o ∈ os, m'[o]? = m[o]?) ∧
        m'.busy ≤ m.busy ∧ Shrinks m m' := by
    intro he
    obtain ⟨m', next', as', h₁, hh, hw', ho, hb⟩ := hw.unhold g
    obtain ⟨ks, hk, g', _⟩ := g.letGo
    rw [← hh] at g'
    refine ⟨m', next', as', _, ks ++ vs, he.trans h₁, by simp [hk, hl], hw', ?_, ?_, ho,
      Nat.le_of_eq hb, unhold_shrinks h₁⟩
    · rw [List.zip_append hk, List.append_assoc]; exact g'
    · rw [release_cons, hh]
  cases w with
  | num n => exact same rfl
  | ref a =>
    obtain ⟨c, _, hc, _⟩ := (g.reads _ List.mem_cons_self).items
    have ha := Memory.of_live hc
    by_cases h1 : mine a = true ∧ c.rc = 1
    · refine same ?_
      simp only [Builds.letGoBy, Builds.unhold, ha]
      rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1.2]
    by_cases h2 : shared a = true ∨ c.rc = 1
    · -- The runtime's.
      obtain ⟨g', _⟩ := Good.release (rs := [(.ref a, v)]) g
      refine ⟨runtimeDrop m a, next, as, ws, vs, ?_, hl,
        ⟨hw.waits.mono fun o hm => ?_, fun o hm => ?_, hw.once,
          fun o l is hd => hw.only o l is ((runtimeDrop_dead ..).1 hd)⟩, ?_, ?_,
        fun o hm => ?_, runtimeDrop_busy m a, .runtime m a⟩
      · simp only [Builds.letGoBy, ha]
        rw [ite_eq_right h1, ite_eq_left h2]
      · obtain ⟨l, is, hd⟩ := hw.waits.dead o hm
        exact ((runtimeDrop_dead ..).2 hd).trans hd.symm
      · obtain ⟨l, is, hd⟩ := hw.now o hm
        exact ⟨l, is, (runtimeDrop_dead ..).2 hd⟩
      · rw [runtimeDrop_heap]; exact g'
      · rw [runtimeDrop_heap]; exact release_append m.heap [.ref a] ws
      · obtain ⟨l, is, hd⟩ := hw.now o hm
        exact ((runtimeDrop_dead ..).2 hd).trans hd.symm
    · refine same ?_
      simp only [Builds.letGoBy, Builds.unhold, ha]
      rw [ite_eq_right h1, ite_eq_right h2]
      by_cases h0 : c.rc = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right fun h => h2 (.inr h)]

theorem Waiting.letGoAll {mine shared : Nat → Bool} {os : List Nat} {ps : List Pair}
    (items : List Word) : ∀ {m : Memory} {next : Option Nat} {as : List Nat} {ws : List Word}
      {us vs : List Val}, items.length = us.length → ws.length = vs.length →
      Waiting m next os as ws → Good m.heap (items.zip us ++ (ws.zip vs ++ ps)) →
      ∃ m' next' as' ws' vs', Builds.letGoAll mine shared m next items = some (m', next') ∧
        ws'.length = vs'.length ∧ Waiting m' next' os as' ws' ∧
        Good m'.heap (ws'.zip vs' ++ ps) ∧ release m.heap (items ++ ws) = release m'.heap ws' ∧
        (∀ o ∈ os, m'[o]? = m[o]?) ∧ m'.busy ≤ m.busy ∧ Shrinks m m' := by
  induction items with
  | nil =>
    intro m next as ws us vs _ hl hw g
    exact ⟨m, next, as, ws, vs, rfl, hl, hw, by simpa using g, rfl, fun _ _ => rfl,
      Nat.le_refl _, fun _ _ => id⟩
  | cons w items ih =>
    intro m next as ws us vs hlen hl hw g
    cases us with
    | nil => simp at hlen
    | cons u us =>
      -- The rest of the fields are code's while the first is released.
      obtain ⟨m₁, next₁, as₁, ws₁, vs₁, h₁, hl₁, hw₁, g₁, hr₁, ho₁, hb₁, hs₁⟩ :=
        hw.letGoBy (mine := mine) (shared := shared) (w := w) (v := u) (ps := items.zip us ++ ps) hl
          (g.perm (List.Perm.cons _ (List.perm_append_comm_assoc _ _ _)))
      obtain ⟨m₂, next₂, as₂, ws₂, vs₂, h₂, hl₂, hw₂, g₂, hr₂, ho₂, hb₂, hs₂⟩ :=
        ih (us := us) (vs := vs₁) (by simpa using hlen) hl₁ hw₁
          (g₁.perm (List.perm_append_comm_assoc _ _ _))
      refine ⟨m₂, next₂, as₂, ws₂, vs₂, by simp only [Builds.letGoAll, h₁, Option.bind_some, h₂],
        hl₂, hw₂, g₂, ?_, fun o hm => (ho₂ o hm).trans (ho₁ o hm), Nat.le_trans hb₂ hb₁,
        hs₁.trans hs₂⟩
      calc release m.heap (w :: items ++ ws)
          = release m.heap ((w :: ws) ++ items) :=
            release_perm (List.Perm.cons _ List.perm_append_comm)
        _ = release (release m₁.heap ws₁) items := by rw [release_append, hr₁]
        _ = release m₁.heap (items ++ ws₁) := by
            rw [← release_append]; exact release_perm List.perm_append_comm
        _ = release m₂.heap ws₂ := hr₂

/-- The objects that wait are the program's. -/
def Ours (mine : Nat → Bool) (m : Memory) : Prop :=
  ∀ (a : Nat) l is, m[a]? = some (.dead l is) → mine a = true

theorem Ours.runtime {mine : Nat → Bool} {m : Memory} (h : Ours mine m) (a : Nat) :
    Ours mine (runtimeDrop m a) := fun o l is hd => h o l is ((runtimeDrop_dead ..).1 hd)

theorem Ours.set {mine : Nat → Bool} {m : Memory} (h : Ours mine m) {a : Nat} {b : Block}
    (hb : mine a = true ∨ ∀ l is, b ≠ .dead l is) : Ours mine (m.set a b) := by
  intro o l is hd
  by_cases he : a = o
  · subst he
    rcases hb with hb | hb
    · exact hb
    · have := (List.getElem?_eq_some_iff.1 hd).1
      rw [List.getElem?_set_self (by simpa using this)] at hd
      cases hd; exact absurd rfl (hb l is)
  · rw [set_other he] at hd; exact h o l is hd

theorem Ours.letGoBy {mine shared : Nat → Bool} {m m' : Memory} {next next' : Option Nat}
    {w : Word} (h : Ours mine m) (hs : Builds.letGoBy mine shared m next w = some (m', next')) :
    Ours mine m' := by
  cases w with
  | num n => cases hs; exact h
  | ref a =>
    unfold Builds.letGoBy at hs
    dsimp only at hs
    split at hs
    · split at hs
      · rename_i h1; cases hs; exact h.set (.inl h1.1)
      split at hs
      · cases hs; exact h.runtime a
      split at hs <;> cases hs
      · exact h
      · exact h.set (.inr (by simp))
    · cases hs

theorem Ours.letGoAll {mine shared : Nat → Bool} {items : List Word} :
    ∀ {m m' : Memory} {next next' : Option Nat}, Ours mine m →
      Builds.letGoAll mine shared m next items = some (m', next') → Ours mine m' := by
  induction items with
  | nil => intro m m' next next' h hs; cases hs; exact h
  | cons w items ih =>
    intro m m' next next' h hs
    obtain ⟨⟨m₁, next₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hs
    exact ih (h.letGoBy h₁) h₂

/-- Each object of the program's, unless it is large, has a layout that names every field of it
that holds an object. -/
def Laid (k : Kinds) (m : Memory) : Prop :=
  ∀ a items, HasFields m a items → k.mine a = true → k.large a = false → Names (k.layout a) items

theorem heap_same {m : Memory} {o : Nat} {l : Option Nat} {is : List Word}
    (ho : m[o]? = some (.dead l is)) : m.heap.write o none = m.heap := by
  refine List.ext_getElem? fun a => ?_
  by_cases he : o = a
  · subst he
    simp [Memory.heap, (List.getElem?_eq_some_iff.1 ho).1, Block.cell?,
      (List.getElem?_eq_some_iff.1 ho).2]
  · simp [Heap.write, List.getElem?_set_ne he]

/-- A large object that waited, given to the runtime with a count of 1: its block is given back,
and the heap is without what only it held. -/
theorem large_turn {m : Memory} {o : Nat} {l : Option Nat} {is : List Word}
    (ho : m[o]? = some (.dead l is)) :
    Memory.heap (runtimeDrop (m.set o (.live ⟨1, is⟩)) o) = release m.heap is ∧
      (runtimeDrop (m.set o (.live ⟨1, is⟩)) o)[o]? = some .free ∧
      Memory.busy (runtimeDrop (m.set o (.live ⟨1, is⟩)) o) + 1 ≤ m.busy := by
  have hlt := (List.getElem?_eq_some_iff.1 ho).1
  have hlive := set_same (b' := .live ⟨1, is⟩) ho
  have hcell : (Memory.heap (m.set o (.live ⟨1, is⟩))).cell? o = some ⟨1, is⟩ := by
    rw [Memory.cell?_heap, hlive]; rfl
  have hheap : Memory.heap (runtimeDrop (m.set o (.live ⟨1, is⟩)) o) = release m.heap is := by
    rw [runtimeDrop_heap, release_ref, hcell]
    simp only [Nat.one_ne_zero, ite_false, ite_true, List.append_nil]
    rw [Memory.heap_set, Heap.write, Heap.write, List.set_set]
    exact congrArg (release · is) (heap_same ho)
  have gone : (release m.heap is).cell? o = none := by
    cases hr : (release m.heap is).cell? o with
    | none => rfl
    | some c =>
      obtain ⟨_, h, _⟩ := (release_leaves _ _).2 hr
      rw [Memory.cell?_heap, ho] at h; cases h
  have hfree : (runtimeDrop (m.set o (.live ⟨1, is⟩)) o)[o]? = some .free := by
    rw [← hheap, runtimeDrop_heap] at gone
    rw [runtimeDrop_at, hlive, Option.map_some]
    dsimp only
    rw [gone]
  refine ⟨hheap, hfree, ?_⟩
  have hb := Memory.busy_set (b' := .free) ho
  simp only [Block.busy] at hb
  have : Memory.busy (runtimeDrop (m.set o (.live ⟨1, is⟩)) o) ≤ Memory.busy (m.set o .free) := by
    refine busy_le_of (by simp [runtimeDrop]) fun i hi => ?_
    by_cases he : o = i
    · subst he; exact hfree
    · rw [set_other he] at hi
      rw [runtimeDrop_at, set_other he, hi]; rfl
  omega

end Builds

end Stilt
