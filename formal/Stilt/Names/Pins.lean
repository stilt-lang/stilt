import Stilt.Names.Sorted

/-!
# Docs pinned to their signatures

A line of `docs.lock` holds a declaration's path, the hash of its signature and the hash of
its doc (docs.pins). A doc is stale when the signature has changed since and the doc hasn't
(docs.stale). Every command that writes source writes the pins again, by four rules
(docs.writing-pins). This file takes the hash as an abstract function of texts and proves
what the rules are for:

- a stale doc has a signature whose text changed, whatever the hash (`stale_changed`), so
  W0002 is never wrong about that;
- a change is missed only when two texts share a hash (`changed_stale`): the hash is 16
  bits long, so it does happen;
- writing the pins twice is writing them once (`write_twice`), and a stale doc stays stale
  until its declaration is replaced or its doc is edited (`write_keeps_stale`,
  `replaced_fresh`).

The texts are abstract here: a declaration has a signature and a doc. What the two texts
are, and that neither formatting nor editing a body changes them, is outside it. A pin whose
path names no declaration goes with the declaration, and one whose declaration has a syntax
error stays: the model has no declaration with a syntax error.
-/

namespace Stilt.Names.Pins

variable {Hash : Type}

/-- A declaration with a doc, by its path, with the two texts that are pinned. -/
structure Decl where
  path : String
  signature : String
  doc : String
  deriving DecidableEq, Repr

/-- A line of `docs.lock` (docs.pins).

Missing from docs.pins: how a line is written, and declarations with a syntax error, which
have no pin. -/
structure Pin (Hash : Type) where
  path : String
  signature : Hash
  doc : Hash
  deriving DecidableEq, Repr

/-- The pin of a declaration as it is now. -/
def pinOf (hash : String → Hash) (d : Decl) : Pin Hash :=
  ⟨d.path, hash d.signature, hash d.doc⟩

/-- A declaration's pin among some. -/
def pinned (lock : List (Pin Hash)) (path : String) : Option (Pin Hash) :=
  lock.find? (·.path = path)

/-- A doc is stale when its pin has another hash for the signature and the same one for the
doc. A doc without a pin is never stale (docs.stale). -/
def Stale (hash : String → Hash) (lock : List (Pin Hash)) (d : Decl) : Prop :=
  ∃ p, pinned lock d.path = some p ∧ p.signature ≠ hash d.signature ∧ p.doc = hash d.doc

/-- W0002 is right: when a doc is stale and its pin was made from a declaration, the
signature's text isn't the one that it was. It needs nothing of the hash (docs.stale). -/
theorem stale_changed {hash : String → Hash} {lock : List (Pin Hash)} {old new : Decl}
    (hp : pinned lock new.path = some (pinOf hash old)) (h : Stale hash lock new) :
    old.signature ≠ new.signature := by
  obtain ⟨p, hp', hs, _⟩ := h
  rw [hp, Option.some.injEq] at hp'
  subst hp'
  exact fun e => hs (by simp [pinOf, e])

/-- A signature that changed under a doc that didn't is stale, unless the two signatures
share a hash. -/
theorem changed_stale {hash : String → Hash} {lock : List (Pin Hash)} {old new : Decl}
    (hp : pinned lock new.path = some (pinOf hash old)) (hd : old.doc = new.doc)
    (hh : hash old.signature ≠ hash new.signature) : Stale hash lock new :=
  ⟨_, hp, hh, by simp [pinOf, hd]⟩

/-- A doc that was edited is never stale, whatever became of the signature (docs.stale). -/
theorem edited_doc {hash : String → Hash} {lock : List (Pin Hash)} {old new : Decl}
    (hp : pinned lock new.path = some (pinOf hash old)) (hh : hash old.doc ≠ hash new.doc) :
    ¬Stale hash lock new := by
  rintro ⟨p, hp', _, hd⟩
  rw [hp, Option.some.injEq] at hp'
  subst hp'
  exact hh hd

/-! ## Writing pins -/

variable [DecidableEq Hash]

/-- The pin that a command leaves for a declaration, where `kept` says that an edit of the
command replaced the declaration by a text with the same signature and doc: a new pin for a
doc that has none, one whose doc changed or one that was replaced, and otherwise the pin
that there was (docs.writing-pins). -/
def rewrite (hash : String → Hash) (lock : List (Pin Hash)) (kept : Decl → Bool) (d : Decl) :
    Pin Hash :=
  match pinned lock d.path with
  | some p => if p.doc = hash d.doc ∧ kept d = false then p else pinOf hash d
  | none => pinOf hash d

/-- The order of a `docs.lock`: that of its paths (docs.lock-file). -/
def before (p q : Pin Hash) : Bool := decide (p.path ≤ q.path)

/-- The `docs.lock` that a command writes: a line for each declaration with a doc, sorted
(docs.writing-pins, docs.lock-file). -/
def write (hash : String → Hash) (lock : List (Pin Hash)) (kept : Decl → Bool)
    (decls : List Decl) : List (Pin Hash) :=
  (decls.map (rewrite hash lock kept)).mergeSort before

theorem rewrite_path (hash : String → Hash) (lock : List (Pin Hash)) (kept : Decl → Bool)
    (d : Decl) : (rewrite hash lock kept d).path = d.path := by
  unfold rewrite
  split
  · next p hp =>
      split
      · simpa using List.find?_some hp
      · rfl
  · rfl

/-- A path names one declaration, or it has no pin (docs.pins). -/
def OnePath (decls : List Decl) : Prop := (decls.map (·.path)).Nodup

/-- The pin of a declaration in the lock that a command writes is the one that the rules
give it. -/
theorem pinned_write {hash : String → Hash} {lock : List (Pin Hash)} {kept : Decl → Bool}
    {decls : List Decl} (h : OnePath decls) {d : Decl} (hd : d ∈ decls) :
    pinned (write hash lock kept decls) d.path = some (rewrite hash lock kept d) := by
  have mem : ∀ p, p ∈ write hash lock kept decls ↔ ∃ e ∈ decls, rewrite hash lock kept e = p :=
    fun p => by
      unfold write
      rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  cases hf : pinned (write hash lock kept decls) d.path with
  | none =>
      exact absurd (List.find?_eq_none.mp hf _ ((mem _).mpr ⟨d, hd, rfl⟩))
        (by simp [rewrite_path])
  | some p =>
      obtain ⟨e, he, rfl⟩ := (mem p).mp (List.mem_of_find?_eq_some hf)
      have : e.path = d.path := by simpa [rewrite_path] using List.find?_some hf
      rw [same_key h he hd this]

/-- A command that edits no more leaves the lock as it is: writing the pins twice is writing
them once. So a run of `stilt fmt` on a formatted package changes no `docs.lock`
(docs.writing-pins). -/
theorem write_twice {hash : String → Hash} {lock : List (Pin Hash)} {kept : Decl → Bool}
    {decls : List Decl} (h : OnePath decls) :
    write hash (write hash lock kept decls) (fun _ => false) decls =
      write hash lock kept decls := by
  have : decls.map (rewrite hash (write hash lock kept decls) fun _ => false) =
      decls.map (rewrite hash lock kept) := by
    refine List.map_congr_left fun d hd => ?_
    rw [rewrite, pinned_write h hd]
    simp only [and_true]
    split
    · rfl
    · next hn =>
        refine absurd ?_ hn
        unfold rewrite
        split
        · split
          · next hc => exact hc.1
          · rfl
        · rfl
  show (decls.map _).mergeSort before = _
  rw [this]
  rfl

/-- A command that doesn't replace a declaration leaves its stale doc stale, however many
files it formats: only an edit clears W0002 (docs.writing-pins, docs.stale).

Missing from docs.writing-pins: which package's pins a command writes, declarations with a
syntax error, and commands whose edits are refused. -/
theorem write_keeps_stale {hash : String → Hash} {lock : List (Pin Hash)}
    {kept : Decl → Bool} {decls : List Decl} (h : OnePath decls) {d : Decl} (hd : d ∈ decls)
    (hk : kept d = false) (hs : Stale hash lock d) :
    Stale hash (write hash lock kept decls) d := by
  obtain ⟨p, hp, hsig, hdoc⟩ := hs
  refine ⟨p, ?_, hsig, hdoc⟩
  rw [pinned_write h hd]
  simp [rewrite, hp, hdoc, hk]

/-- W0002's fix, an edit that sends the declaration back as it is, clears it (docs.stale).

Missing from docs.stale: where and when W0002 is reported. -/
theorem replaced_fresh {hash : String → Hash} {lock : List (Pin Hash)} {kept : Decl → Bool}
    {decls : List Decl} (h : OnePath decls) {d : Decl} (hd : d ∈ decls)
    (hk : kept d = true) : ¬Stale hash (write hash lock kept decls) d := by
  rintro ⟨p, hp, hs, _⟩
  rw [pinned_write h hd, Option.some.injEq] at hp
  subst hp
  unfold rewrite at hs
  split at hs
  · simp [hk, pinOf] at hs
  · simp [pinOf] at hs

/-- The lock doesn't depend on the order in which the declarations are found: it is sorted
by their paths (docs.lock-file).

Missing from docs.lock-file: which programs have a `docs.lock`, and lines that pin
nothing. -/
theorem write_order {hash : String → Hash} {lock : List (Pin Hash)} {kept : Decl → Bool}
    {decls decls' : List Decl} (h : OnePath decls) (hp : decls.Perm decls') :
    write hash lock kept decls = write hash lock kept decls' := by
  refine sort_order (key := Pin.path) (le := fun x y => decide (x ≤ y))
    (fun x y => by simpa using String.le_total x y)
    (fun x y z => by simpa using String.le_trans)
    (fun x y h h' => String.le_antisymm (by simpa using h) (by simpa using h')) ?_ (hp.map _)
  rw [List.map_map]
  exact (List.map_congr_left fun d _ => rewrite_path hash lock kept d) ▸ h

/-! ## Examples -/

/-- A signature hash that tells nothing but the length, to show both sides. -/
def len (s : String) : Nat := s.length

def weight : Decl := ⟨"main.weight", "fn weight(o: Order) -> f64 {}", "Its weight."⟩
/-- `weight` with one more parameter, and its doc as it was. -/
def weighed : Decl :=
  ⟨"main.weight", "fn weight(o: Order, unit: Unit) -> f64 {}", "Its weight."⟩

example : Stale len [pinOf len weight] weighed := ⟨_, rfl, by decide, by decide⟩
example : ¬Stale len [] weighed := by rintro ⟨_, h, _⟩; cases h
/-- Two signatures with one hash: the change is missed. -/
example : ¬Stale len [pinOf len weight]
    { weight with signature := "fn weight(o: Order) -> i64 {}" } := by
  rintro ⟨p, h, hs, _⟩
  cases h
  exact hs (by decide)

end Stilt.Names.Pins
