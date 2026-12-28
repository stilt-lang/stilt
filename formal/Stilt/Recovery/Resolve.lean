import Stilt.Recovery.Splice

/-!
# Which part an address names, and which edits are refused

`resolve` finds the part of an address with a hash, or gives the refusal of edits.refusals. The
canonical text of a part and the hash of a text are parameters, `Hashing`: nothing here depends
on BLAKE3. `collision` proves what no hash of four hexadecimal digits can promise: some two
texts have one hash. So an edit that isn't refused was made for the part's current text, or for
another text of the same hash (`made_for_the_text`).

`refusals_are_exact` gives when each refusal happens.
-/

namespace Stilt.Recovery.Edits

/-- The canonical text of a part (edits.canonical-text) and the hash of a text (edits.hash).

Missing from edits.hash: BLAKE3. The hash is any function into the numbers of four hexadecimal
digits. -/
structure Hashing where
  canon : Node → List Char
  hash : List Char → BitVec 16

/-- The hash of a part. -/
def Hashing.of (H : Hashing) (n : Node) : BitVec 16 := H.hash (H.canon n)

mutual

/-- The parts of a node, each with its place and its address. -/
def Node.addrs : Node → List (Place × Addr)
  | .text _ => []
  | .group a ns => (a.toList.map fun a => ([], a)) ++ addrsFrom 0 ns

/-- Those of a list of nodes, the first of which is at `i`. -/
def addrsFrom (i : Nat) : List Node → List (Place × Addr)
  | [] => []
  | n :: ns => n.addrs.map (fun x => (i :: x.1, x.2)) ++ addrsFrom (i + 1) ns

end

/-- The places of the parts that an address names (edits.reading-paths). -/
def Node.hits (n : Node) (a : Addr) : List Place := (n.addrs.filter fun x => x.2 = a).map (·.1)

/-- Why an edit is refused (edits.refusals).

Missing from edits.refusals: E0700, which is about an address that isn't one, and the parts of
`std` and of dependencies, which no edit changes. -/
inductive Refusal where
  /-- E0701. -/
  | noPart
  /-- E0702. -/
  | ambiguous
  /-- E0703. -/
  | stale
  /-- E0704. -/
  | notItsPart
  deriving DecidableEq

/-- **The part that an address with a hash names**: of the parts with its path, the one with its
hash (edits.one-part-per-path, edits.refusals). -/
def resolve (H : Hashing) (n : Node) (a : Addr) (h : BitVec 16) : Except Refusal Place :=
  if n.hits a = [] then .error .noPart
  else match (n.hits a).filter fun p => (n.at p).any fun m => H.of m = h with
    | [p] => .ok p
    | [] => .error .stale
    | _ => .error .ambiguous

/-! ## The parts of a node -/

theorem mem_addrsFrom {q : Place} {a : Addr} : ∀ {ns : List Node} {i : Nat},
    (q, a) ∈ addrsFrom i ns → ∃ j p m, q = (i + j) :: p ∧ ns[j]? = some m ∧ (p, a) ∈ m.addrs
  | n :: ns, i, h => by
    simp only [addrsFrom, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨p, b⟩, h, he⟩ | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨0, p, n, rfl, rfl, h⟩
    · obtain ⟨j, p, m, rfl, h1, h2⟩ := mem_addrsFrom h
      exact ⟨j + 1, p, m, by rw [Nat.add_right_comm, Nat.add_assoc], by simpa using h1, h2⟩

/-- A part that is listed is at its place, with its address. -/
theorem at_of_mem : ∀ {q : Place} {n : Node} {a : Addr}, (q, a) ∈ n.addrs →
    ∃ ns, n.at q = some (.group (some a) ns)
  | q, .group b ns, a, h => by
    simp only [Node.addrs, List.mem_append, List.mem_map, Option.mem_toList] at h
    rcases h with ⟨c, hc, he⟩ | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      subst hc
      exact ⟨ns, rfl⟩
    · obtain ⟨j, p, m, rfl, h1, h2⟩ := mem_addrsFrom h
      obtain ⟨ms, h3⟩ := at_of_mem h2
      exact ⟨ms, by simp [Node.at, h1, h3]⟩

theorem addrsFrom_append : ∀ {ns ms : List Node} {i : Nat},
    addrsFrom i (ns ++ ms) = addrsFrom i ns ++ addrsFrom (i + ns.length) ms
  | [], _, _ => rfl
  | n :: ns, ms, i => by
    simp [addrsFrom, addrsFrom_append (ns := ns), List.append_assoc, Nat.add_assoc,
      Nat.add_comm 1]

/-- The parts of a file after an edit: the ones around it as they were, and the new part's. -/
theorem addrs_put : ∀ {n : Node} {p : Place} {m : Node}, n.at p = some m →
    ∃ before after, n.addrs = before ++ m.addrs.map (fun x => (p ++ x.1, x.2)) ++ after ∧
      ∀ m', (n.put p m').addrs = before ++ m'.addrs.map (fun x => (p ++ x.1, x.2)) ++ after
  | n, [], m, h => by
    cases n <;> (cases h; exact ⟨[], [], by simp, fun m' => by simp [Node.put]⟩)
  | .text _, _ :: _, _, h => by simp [Node.at] at h
  | .group a ns, i :: p, m, h => by
    simp only [Node.at, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, h⟩ := h
    obtain ⟨before, after, h1, h2⟩ := addrs_put h
    obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.1 hk
    have hs : ns = ns.take i ++ k :: ns.drop (i + 1) := by
      rw [← hk, List.getElem_cons_drop, List.take_append_drop]
    have hl : (ns.take i).length = i := by simp; omega
    refine ⟨(a.toList.map fun a => ([], a)) ++ addrsFrom 0 (ns.take i) ++
      before.map (fun x => (i :: x.1, x.2)), after.map (fun x => (i :: x.1, x.2)) ++
      addrsFrom (i + 1) (ns.drop (i + 1)), ?_, fun m' => ?_⟩
    · simp only [Node.addrs]
      conv => lhs; rw [hs]
      simp [addrsFrom_append, addrsFrom, hl, h1, List.append_assoc, Function.comp_def]
    · simp only [Node.put, Node.addrs]
      rw [List.modify_eq_take_cons_drop hi, hk]
      simp [addrsFrom_append, addrsFrom, hl, h2, List.append_assoc, Function.comp_def]

/-- The same for the parts of one address. -/
theorem hits_put {n : Node} {p : Place} {m : Node} (h : n.at p = some m) (a : Addr) :
    ∃ before after, n.hits a = before ++ (m.hits a).map (p ++ ·) ++ after ∧
      ∀ m', (n.put p m').hits a = before ++ (m'.hits a).map (p ++ ·) ++ after := by
  obtain ⟨before, after, h1, h2⟩ := addrs_put h
  refine ⟨(before.filter fun x => x.2 = a).map (·.1), (after.filter fun x => x.2 = a).map (·.1), ?_,
    fun m' => ?_⟩
  · simp [Node.hits, h1, List.filter_map, Function.comp_def]
  · simp [Node.hits, h2, List.filter_map, Function.comp_def]

/-! ## Refusals -/

/-- The parts of an address with a hash. -/
def Node.matching (H : Hashing) (n : Node) (a : Addr) (h : BitVec 16) : List Place :=
  (n.hits a).filter fun p => (n.at p).any fun m => H.of m = h

/-- **When each refusal happens** (edits.refusals): E0701 when no part has the path, E0703 when
none of those that have it has the hash, and E0702 when two of them do. An address that one part
answers is not refused. -/
theorem refusals_are_exact (H : Hashing) (n : Node) (a : Addr) (h : BitVec 16) :
    (resolve H n a h = .error .noPart ↔ n.hits a = []) ∧
      (resolve H n a h = .error .stale ↔ n.hits a ≠ [] ∧ n.matching H a h = []) ∧
      (resolve H n a h = .error .ambiguous ↔ 2 ≤ (n.matching H a h).length) ∧
      (∀ p, resolve H n a h = .ok p ↔ n.matching H a h = [p]) := by
  have hm : n.hits a = [] → n.matching H a h = [] := fun h' => by simp [Node.matching, h']
  unfold resolve
  rw [show ((n.hits a).filter fun p => (n.at p).any fun m => decide (H.of m = h)) =
    n.matching H a h from rfl]
  by_cases h0 : n.hits a = []
  · simp [h0, hm h0]
  · simp only [h0, ite_false]
    match hl : n.matching H a h with
    | [] => simp [h0]
    | [p] => simp [h0]
    | p :: q :: l => simp [h0]

/-- The part that an address names has its path and its hash. -/
theorem at_of_resolve {H : Hashing} {n : Node} {a : Addr} {h : BitVec 16} {p : Place}
    (hr : resolve H n a h = .ok p) :
    p ∈ n.hits a ∧ ∃ ns, n.at p = some (.group (some a) ns) ∧ H.of (.group (some a) ns) = h := by
  have hm := ((refusals_are_exact H n a h).2.2.2 p).1 hr
  have hp : p ∈ n.matching H a h := by rw [hm]; exact List.mem_singleton_self p
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
  refine ⟨h1, ?_⟩
  obtain ⟨⟨q, b⟩, h3, h4⟩ := List.mem_map.1 h1
  obtain ⟨h5, h6⟩ := List.mem_filter.1 h3
  cases h4
  cases (by simpa using h6 : b = a)
  obtain ⟨ns, h7⟩ := at_of_mem h5
  refine ⟨ns, h7, ?_⟩
  rw [h7] at h2
  simpa using h2

/-! ## What a hash of four digits can't promise -/

theorem length_le_of_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ {l m : List α}, l.Nodup →
    (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have hx := h x List.mem_cons_self
    have := length_le_of_nodup (m := m.erase x) h2 fun y hy =>
      (List.mem_erase_of_ne fun hxy : y = x => h1 (hxy ▸ hy)).2 (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map h2 fun a ha b hb =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    rw [h y (List.mem_cons_of_mem _ hy) x List.mem_cons_self he] at hy
    exact h1 hy

/-- **Two texts have one hash**, whatever the hash is: there are more texts than hashes of four
hexadecimal digits (edits.hash). -/
theorem collision (hash : List Char → BitVec 16) : ∃ s t, s ≠ t ∧ hash s = hash t := by
  apply Classical.byContradiction
  intro hno
  have inj : ∀ s t, hash s = hash t → s = t := fun s t h =>
    Classical.byContradiction fun hst => hno ⟨s, t, hst, h⟩
  have h1 := nodup_map (f := fun n => hash (List.replicate n 'a')) (List.nodup_range (n := 65537))
    fun x _ y _ h => by simpa using congrArg List.length (inj _ _ h)
  have h2 := length_le_of_nodup (m := (List.range 65536).map (BitVec.ofNat 16)) h1 fun x _ =>
    List.mem_map.2 ⟨x.toNat, List.mem_range.2 x.isLt, by simp⟩
  simp only [List.length_map, List.length_range] at h2
  omega

/-- **An edit that isn't refused was made for the part's current text**, or for another text with
its hash (edits.refusals): `seen` is the canonical text that the edit's author read. -/
theorem made_for_the_text {H : Hashing} {n : Node} {a : Addr} {p : Place} {seen : List Char}
    (hr : resolve H n a (H.hash seen) = .ok p) :
    ∃ m, n.at p = some m ∧ (H.canon m = seen ∨ (H.canon m ≠ seen ∧ H.hash (H.canon m) = H.hash seen)) := by
  obtain ⟨_, ns, h1, h2⟩ := at_of_resolve hr
  exact ⟨_, h1, (Classical.em _).imp id fun h => ⟨h, h2⟩⟩

end Stilt.Recovery.Edits
