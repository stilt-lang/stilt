import Stilt.Recovery.Reached

/-!
# Edits of what a map was built with

A map finds a key by the hash that the key had when it was inserted, and by `eq` among the keys of
that hash (std.finding-keys). So a map that a program holds relies on the answers that the impls of
`Hash` and `Eq` gave when it was built, and a heap on those of `Ord`. An edit of the body of one of
these members, or of a function that it calls, changes no declaration, and still starts the program
again (repl.bindings-across-edits, run.starting-again).

This module proves that the rule is the right one. An edit whose bodies no member reaches leaves
every answer (`answer_kept`), so every lookup gives what it gave (`lookups_kept`). A map keeps
all the keys that it holds exactly when the edit keeps their hashes (`Table.keeps_keys_iff`).
`a_changed_hash_loses_a_key`, `a_changed_eq_loses_a_key` and `a_changed_order_breaks_a_heap` are
edits of lawful impls that lose a key or an order.
-/

namespace Stilt.Edits

open Recovery

/-- The entries of a map in insertion order: each with the hash that its key had when it was
inserted, which the map keeps, its key and its value. -/
abbrev Table (κ υ : Type) := List (Nat × κ × υ)

namespace Table

variable {κ υ : Type}

/-- The value of a key: that of the first stored key of the same hash that `eq`, whose receiver is
the key looked for, finds equal to it (std.finding-keys). -/
def find (hash : κ → Nat) (eq : κ → κ → Bool) (t : Table κ υ) (k : κ) : Option υ :=
  (t.find? fun e => e.1 == hash k && eq k e.2.1).map fun e => e.2.2

/-- `m[k] = v`: a key that the map finds keeps its place and its stored key, and any other goes
last, with its hash. -/
def insert (hash : κ → Nat) (eq : κ → κ → Bool) (t : Table κ υ) (k : κ) (v : υ) : Table κ υ :=
  match t with
  | [] => [(hash k, k, v)]
  | e :: t =>
    if e.1 == hash k && eq k e.2.1 then (e.1, e.2.1, v) :: t else e :: insert hash eq t k v

/-- The map that inserting the entries in order gives. -/
def build (hash : κ → Nat) (eq : κ → κ → Bool) (entries : List (κ × υ)) : Table κ υ :=
  entries.foldl (fun t e => t.insert hash eq e.1 e.2) []

/-- Each entry holds the hash that its key has. -/
def Hashed (hash : κ → Nat) (t : Table κ υ) : Prop := ∀ e ∈ t, e.1 = hash e.2.1

theorem Hashed.insert {hash : κ → Nat} {eq : κ → κ → Bool} {k : κ} {v : υ} :
    ∀ {t : Table κ υ}, t.Hashed hash → (t.insert hash eq k v).Hashed hash
  | [], _ => by simp [Table.insert, Hashed]
  | e :: t, h => by
    have he := h e List.mem_cons_self
    have ht : Hashed hash t := fun e' h' => h e' (List.mem_cons_of_mem _ h')
    unfold Table.insert
    split
    · intro e' h'
      rcases List.mem_cons.1 h' with rfl | h'
      · exact he
      · exact ht e' h'
    · intro e' h'
      rcases List.mem_cons.1 h' with rfl | h'
      · exact he
      · exact ht.insert e' h'

theorem hashed_build (hash : κ → Nat) (eq : κ → κ → Bool) (entries : List (κ × υ)) :
    (build hash eq entries).Hashed hash := by
  unfold build
  suffices ∀ t : Table κ υ, t.Hashed hash →
      (entries.foldl (fun t e => t.insert hash eq e.1 e.2) t).Hashed hash from
    this [] fun _ h => nomatch h
  induction entries with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun t h => ih _ h.insert

/-- The answers for the key looked for are all that a lookup reads of the impls. -/
theorem find_congr {hash hash' : κ → Nat} {eq eq' : κ → κ → Bool} {t : Table κ υ} {k : κ}
    (hh : hash' k = hash k) (he : ∀ e ∈ t, eq' k e.2.1 = eq k e.2.1) :
    t.find hash' eq' k = t.find hash eq k := by
  unfold find
  simp only [hh]
  congr 1
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [List.find?_cons, he e List.mem_cons_self]
    rw [ih fun e' h' => he e' (List.mem_cons_of_mem _ h')]

/-- **A map keeps the keys that it holds exactly when an edit keeps their hashes**
(repl.bindings-across-edits). `eq` is equality here, so a lookup that finds an entry finds the key
that was asked for: no other key stands for one that is lost. -/
theorem keeps_keys_iff {hash hash' : κ → Nat} {eq : κ → κ → Bool}
    (he : ∀ k k', eq k k' = true ↔ k = k') (entries : List (κ × υ)) :
    (∀ e ∈ build hash eq entries, ((build hash eq entries).find hash' eq e.2.1).isSome) ↔
      ∀ e ∈ build hash eq entries, hash' e.2.1 = hash e.2.1 := by
  have hb := hashed_build hash eq entries
  generalize build hash eq entries = t at hb ⊢
  constructor
  · intro h e hm
    have hs := h e hm
    rw [find, Option.isSome_map, List.find?_isSome] at hs
    obtain ⟨e', hm', h'⟩ := hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rw [← h'.1, hb e' hm', (he _ _).1 h'.2]
  · intro h e hm
    rw [find, Option.isSome_map, List.find?_isSome]
    refine ⟨e, hm, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [hb e hm, h e hm], (he _ _).2 rfl⟩

end Table

/-! ## The answers of a program's impls -/

section

variable {σ : Type}

/-- Evaluating `e` ends with the value `v` and reaches no body of the functions in `B`: it ends so
with bodies there that never end. -/
def AnswersWithout (B : Name → Bool) (D : Decls) (M : Memory σ) (s : σ) (n : Nat) (e : Expr)
    (v : Value) : Prop :=
  ∃ s', eval (replaceBodies B (fun _ => endless) D) M n e s = .done v s'

/-- The value that evaluating `e` ends with, if it ends with one. -/
def answer? (D : Decls) (M : Memory σ) (s : σ) (n : Nat) (e : Expr) : Option Value :=
  match eval D M n e s with
  | .done v _ => some v
  | _ => none

/-- **An edit changes no answer that reaches none of the bodies it changes**, directly or through
other functions (repl.bindings-across-edits). `D'` is `D` with other bodies for the functions in
`B`, and `e` is a call of a member of an impl. -/
theorem answer_kept {B : Name → Bool} {D D' : Decls} (h : Elsewhere (fun f => B f = true) D D')
    {M : Memory σ} {s : σ} {n : Nat} {e : Expr} {v : Value} (hn : AnswersWithout B D M s n e v) :
    answer? D M s n e = some v ∧ answer? D' M s n e = some v := by
  obtain ⟨s', hs⟩ := hn
  have silent : Silent (fun f => B f = true) (replaceBodies B (fun _ => endless) D) :=
    silent_replaceBodies B D
  have old := elsewhere_original B (fun _ => endless) D
  have h1 := eval_elsewhere old silent M n e s
  have h2 := eval_elsewhere (old.trans h) silent M n e s
  rw [hs] at h1 h2
  exact ⟨by rw [answer?, show eval D M n e s = _ from h1],
    by rw [answer?, show eval D' M n e s = _ from h2]⟩

/-- The calls that a map makes of the impls of its key type: `hashOf k` is the call `k.hash()`, and
`eqOf k k'` the call `k.eq(k')`. -/
structure Asked (κ : Type) where
  hashOf : κ → Expr
  eqOf : κ → κ → Expr

/-- The hash of a key in a program. -/
def Asked.hash {κ : Type} (a : Asked κ) (D : Decls) (M : Memory σ) (s : σ) (n : Nat) (k : κ) :
    Nat :=
  match answer? D M s n (a.hashOf k) with
  | some (.int i) => i.toNat
  | _ => 0

/-- Whether two keys are equal in a program. -/
def Asked.eq {κ : Type} (a : Asked κ) (D : Decls) (M : Memory σ) (s : σ) (n : Nat) (k k' : κ) :
    Bool :=
  match answer? D M s n (a.eqOf k k') with
  | some (.bool b) => b
  | _ => false

/-- **A map that a program holds answers each lookup after an edit as before it**, whichever
entries it was built from, when the calls of `hash` and `eq` that the lookup makes reach no body
that the edit changes. So an edit of any other body leaves the maps of a running program as they
are, and is patched (run.patches). -/
theorem lookups_kept {κ υ : Type} {B : Name → Bool} {D D' : Decls}
    (h : Elsewhere (fun f => B f = true) D D') {M : Memory σ} {s : σ} {n : Nat} {a : Asked κ}
    {t : Table κ υ} {k : κ} (hk : ∃ v, AnswersWithout B D M s n (a.hashOf k) v)
    (he : ∀ e ∈ t, ∃ v, AnswersWithout B D M s n (a.eqOf k e.2.1) v) :
    t.find (a.hash D' M s n) (a.eq D' M s n) k = t.find (a.hash D M s n) (a.eq D M s n) k := by
  refine Table.find_congr ?_ fun e hm => ?_
  · obtain ⟨v, hv⟩ := hk
    simp only [Asked.hash, answer_kept h hv]
  · obtain ⟨v, hv⟩ := he e hm
    simp only [Asked.eq, answer_kept h hv]

end

/-! ## Edits that the rule is for -/

/-- A map of the key 3, looked up after `hash` changes from `k` to `31 * k + 5`: both are lawful,
and the map, which still holds the key, doesn't find it. The map that the edited program builds
does, so the program starts again (run.starting-again). -/
theorem a_changed_hash_loses_a_key :
    let edited := fun k : Nat => 31 * k + 5
    let held := Table.build (fun k : Nat => k) (· == ·) [(3, "three")]
    held.find (fun k => k) (· == ·) 3 = some "three" ∧ held.find edited (· == ·) 3 = none ∧
      (Table.build edited (· == ·) [(3, "three")]).find edited (· == ·) 3 = some "three" := by
  decide

/-- `eq` changes from equality modulo 5 to equality, with a `hash` that both keep: the map held 1
for the key 6, and its lookup answers otherwise after the edit. -/
theorem a_changed_eq_loses_a_key :
    let hash := fun k : Nat => k % 5
    let held := Table.build hash (fun k k' => k % 5 == k' % 5) [(1, "one")]
    held.find hash (fun k k' => k % 5 == k' % 5) 6 = some "one" ∧
      held.find hash (· == ·) 6 = none := by
  decide

/-- `items` is in the order of a binary heap: element `i` is no greater than elements `2i + 1` and
`2i + 2` (std.heap). -/
def IsHeap (le : Nat → Nat → Bool) (items : List Nat) : Bool :=
  (List.range items.length).all fun i => [2 * i + 1, 2 * i + 2].all fun j =>
    match items[i]?, items[j]? with
    | some a, some b => le a b
    | _, _ => true

/-- A heap built with one `compare` is none with the opposite one, so its first element is not the
smallest of the new order. -/
theorem a_changed_order_breaks_a_heap :
    IsHeap (fun a b => decide (a ≤ b)) [2, 7] = true ∧
      IsHeap (fun a b => decide (b ≤ a)) [2, 7] = false := by
  decide

end Stilt.Edits
