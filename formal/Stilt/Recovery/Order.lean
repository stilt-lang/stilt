/-!
# The order and the place of diagnostics

A diagnostic is compared by its code, its file and where it is in it. `Observed.le` orders them
by file, then place, then code, as both implementations write them. The order is total, so
sorting what was found gives one list whatever order it was found in: `sorted_unique`. No
conformance test compares the order; it is what keeps two runs of a command alike.

An error that involves several places is reported at the last of them, by the bytes of the
files' paths and then by position (errors.several-places). `lastPlace` chooses it, and
`lastPlace_perm` says that the choice depends on the places alone, not on the order in which an
implementation meets them. For declarations of one name, `twice` reports each but the first,
which is the one that the rest of the program sees.
-/

namespace Stilt.Recovery

/-! ## Bytes in order -/

/-- Whether a path sorts before another, or is it, by their bytes. -/
def bytesLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && bytesLe as bs)

theorem bytesLe_refl : ∀ a : List UInt8, bytesLe a a = true
  | [] => rfl
  | a :: as => by simp [bytesLe, bytesLe_refl as]

theorem bytesLe_total : ∀ a b : List UInt8, bytesLe a b = true ∨ bytesLe b a = true
  | [], _ => .inl rfl
  | _ :: _, [] => .inr rfl
  | a :: as, b :: bs => by
    simp only [bytesLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    rcases UInt8.lt_or_lt_of_ne (a := a) (b := b) |> fun h => Classical.em (a = b) |>.imp id h with
      rfl | h | h
    · rcases bytesLe_total as bs with h | h
      · exact .inl (.inr ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, h⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)

theorem bytesLe_antisymm : ∀ {a b : List UInt8}, bytesLe a b = true → bytesLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bytesLe] at h
  | _ :: _, [], h, _ => by simp [bytesLe] at h
  | a :: as, b :: bs, h, h' => by
    simp only [bytesLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h h'
    rcases h with h | ⟨rfl, h⟩
    · rcases h' with h' | ⟨rfl, _⟩
      · exact absurd h' (UInt8.lt_asymm h)
      · exact absurd h (UInt8.lt_irrefl _)
    · rcases h' with h' | ⟨_, h'⟩
      · exact absurd h' (UInt8.lt_irrefl _)
      · rw [bytesLe_antisymm h h']

theorem bytesLe_trans : ∀ {a b c : List UInt8}, bytesLe a b = true → bytesLe b c = true →
    bytesLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [bytesLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [bytesLe] at h
  | a :: as, b :: bs, c :: cs, h, h' => by
    simp only [bytesLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h h' ⊢
    rcases h with h | ⟨rfl, h⟩
    · rcases h' with h' | ⟨rfl, _⟩
      · exact .inl (UInt8.lt_trans h h')
      · exact .inl h
    · rcases h' with h' | ⟨rfl, h'⟩
      · exact .inl h'
      · exact .inr ⟨rfl, bytesLe_trans h h'⟩

/-! ## Places -/

/-- A place in a program: a file, by the bytes of its path, and a position in it. -/
structure Place where
  file : List UInt8
  pos : Nat
  deriving DecidableEq, Repr

/-- Whether a place comes before another, or is it. -/
def Place.le (a b : Place) : Bool :=
  if a.file = b.file then a.pos ≤ b.pos else bytesLe a.file b.file

theorem Place.le_refl (a : Place) : a.le a = true := by simp [Place.le]

theorem Place.le_total (a b : Place) : a.le b = true ∨ b.le a = true := by
  by_cases h : a.file = b.file
  · simp only [Place.le, h, ite_true, decide_eq_true_eq]; omega
  · have h' : ¬b.file = a.file := fun h' => h h'.symm
    simp only [Place.le, h, h', ite_false]
    exact bytesLe_total _ _

theorem Place.le_antisymm {a b : Place} (h : a.le b = true) (h' : b.le a = true) : a = b := by
  obtain ⟨f, p⟩ := a
  obtain ⟨g, q⟩ := b
  by_cases hf : f = g
  · subst hf
    simp only [Place.le, ite_true, decide_eq_true_eq] at h h'
    rw [Nat.le_antisymm h h']
  · have hg : ¬g = f := fun h => hf h.symm
    simp only [Place.le, hf, hg, ite_false] at h h'
    exact absurd (bytesLe_antisymm h h') hf

theorem Place.le_trans {a b c : Place} (h : a.le b = true) (h' : b.le c = true) :
    a.le c = true := by
  obtain ⟨f, p⟩ := a
  obtain ⟨g, q⟩ := b
  obtain ⟨e, r⟩ := c
  by_cases hf : f = g
  · subst hf
    by_cases hg : f = e
    · subst hg
      simp only [Place.le, ite_true, decide_eq_true_eq] at *
      omega
    · simpa [Place.le, hg] using h'
  · by_cases hg : g = e
    · subst hg; simpa [Place.le, hf] using h
    · simp only [Place.le, hf, hg, ite_false] at h h'
      have h3 := bytesLe_trans h h'
      by_cases he : f = e
      · subst he; exact absurd (bytesLe_antisymm h h') hf
      · simpa [Place.le, he] using h3

/-! ## The place of an error of several places -/

/-- The last of the places that an error involves (errors.several-places). -/
def lastPlace : List Place → Option Place
  | [] => none
  | a :: as =>
    match lastPlace as with
    | none => some a
    | some b => some (if a.le b then b else a)

theorem lastPlace_spec : ∀ {l : List Place} {b : Place}, lastPlace l = some b →
    b ∈ l ∧ ∀ a ∈ l, a.le b = true
  | [], _, h => by simp [lastPlace] at h
  | a :: as, b, h => by
    simp only [lastPlace] at h
    split at h
    · rename_i hn
      cases as with
      | nil =>
        cases h
        exact ⟨List.mem_cons_self, fun c hc => by
          rw [List.mem_singleton.1 hc]; exact Place.le_refl _⟩
      | cons c cs =>
        simp only [lastPlace] at hn
        split at hn <;> simp at hn
    · rename_i c hc
      obtain ⟨hm, hl⟩ := lastPlace_spec hc
      cases h
      by_cases hac : a.le c = true
      · rw [ite_eq_left hac]
        refine ⟨List.mem_cons_of_mem _ hm, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact hac
        · exact hl e he
      · rw [ite_eq_right hac]
        refine ⟨List.mem_cons_self, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact Place.le_refl _
        · exact Place.le_trans (hl e he) ((Place.le_total a c).resolve_left hac)

theorem lastPlace_isSome {l : List Place} (h : l ≠ []) : ∃ b, lastPlace l = some b := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as =>
    simp only [lastPlace]
    split <;> exact ⟨_, rfl⟩

/-- **An error that involves several places has one place**, whatever the order in which an
implementation meets them: the one in the file whose path sorts last, at the last position in
that file (errors.several-places).

Missing from errors.several-places: constant cycles and overlapping impls, which are places here as
the others are. `Stilt.Names.CyclePlaces` has import cycles. -/
theorem lastPlace_perm {l m : List Place} (h : ∀ a, a ∈ l ↔ a ∈ m) : lastPlace l = lastPlace m := by
  by_cases hl : l = []
  · subst hl
    have : m = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (h a).2 ha
    rw [this]
  · obtain ⟨b, hb⟩ := lastPlace_isSome hl
    have hm : m ≠ [] := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
      exact List.ne_nil_of_mem ((h a).1 ha)
    obtain ⟨c, hc⟩ := lastPlace_isSome hm
    obtain ⟨h1, h2⟩ := lastPlace_spec hb
    obtain ⟨h3, h4⟩ := lastPlace_spec hc
    rw [hb, hc, Place.le_antisymm (h4 b ((h b).1 h1)) (h2 c ((h c).2 h3))]

/-! ## Declarations of one name -/

/-- The declarations of a namespace in the order of the program, each with its name and its
place. -/
abbrev Declared := List (String × Place)

/-- The places of the declarations whose name an earlier one has (E0208). -/
def twice : List String → Declared → List Place
  | _, [] => []
  | seen, (x, p) :: ds => (if x ∈ seen then [p] else []) ++ twice (x :: seen) ds

/-- The declaration that the rest of the program sees: the first of its name. -/
def seenDecl (ds : Declared) (x : String) : Option Place := (ds.find? (·.1 = x)).map Prod.snd

theorem twice_append (seen : List String) (ds es : Declared) :
    twice seen (ds ++ es) = twice seen ds ++ twice ((ds.map Prod.fst).reverse ++ seen) es := by
  induction ds generalizing seen with
  | nil => simp [twice]
  | cons d ds ih => simp [twice, ih, List.append_assoc]

/-- A name declared `n + 1` times gives `n` errors: each declaration after the first is one. -/
theorem twice_count (x : String) (ps : List Place) (p : Place) :
    (twice [] ((x, p) :: ps.map (x, ·))) = ps := by
  have : ∀ seen, x ∈ seen → twice seen (ps.map (x, ·)) = ps := by
    induction ps with
    | nil => intro _ _; rfl
    | cons q ps ih =>
      intro seen hx
      simp [twice, hx, ih (x :: seen) List.mem_cons_self]
  simpa [twice] using this [x] List.mem_cons_self

theorem mem_twice {seen : List String} {ds : Declared} {p : Place} (h : p ∈ twice seen ds) :
    ∃ l x r, ds = l ++ (x, p) :: r ∧ (x ∈ seen ∨ ∃ q, (x, q) ∈ l) := by
  induction ds generalizing seen with
  | nil => simp [twice] at h
  | cons d ds ih =>
    obtain ⟨y, q⟩ := d
    simp only [twice, List.mem_append] at h
    rcases h with h | h
    · by_cases hy : y ∈ seen
      · simp only [hy, ite_true, List.mem_singleton] at h
        subst h
        exact ⟨[], y, ds, rfl, .inl hy⟩
      · simp [hy] at h
    · obtain ⟨l, x, r, rfl, hx⟩ := ih h
      refine ⟨(y, q) :: l, x, r, rfl, ?_⟩
      rcases hx with hx | ⟨p', hx⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr ⟨q, List.mem_cons_self⟩
        · exact .inl hx
      · exact .inr ⟨p', List.mem_cons_of_mem _ hx⟩

/-- **The error is at the later declaration, and the program sees the earlier one**
(errors.several-places): where two declarations of a name are reported at `p`, `p` isn't the
place of the one that the rest of the program sees, when places are distinct. -/
theorem twice_not_seen {ds : Declared} (hd : (ds.map Prod.snd).Nodup) {p : Place}
    (h : p ∈ twice [] ds) : ∀ x, seenDecl ds x ≠ some p := by
  intro y hy
  obtain ⟨l, x, r, rfl, hx⟩ := mem_twice h
  obtain ⟨q, hq⟩ := hx.resolve_left List.not_mem_nil
  simp only [seenDecl, Option.map_eq_some_iff] at hy
  obtain ⟨⟨y', p'⟩, hf, rfl⟩ := hy
  -- The declaration found at `p` is the one after `l`, whose name `l` holds already.
  have hmem := List.mem_of_find?_eq_some hf
  have hy' : y' = y := by simpa using List.find?_some hf
  subst hy'
  rw [List.map_append, List.map_cons, List.nodup_append] at hd
  obtain ⟨_, hnr, hlr⟩ := hd
  have hin : ∀ z, (z, p') ∈ l → False := fun z hz =>
    hlr p' (List.mem_map_of_mem hz) p' List.mem_cons_self rfl
  rw [List.find?_append] at hf
  have hl : l.find? (·.1 = y') = none := by
    cases hl : l.find? (·.1 = y') with
    | none => rfl
    | some e =>
      rw [hl] at hf
      cases hf
      exact (hin y' (List.mem_of_find?_eq_some hl)).elim
  have hxy : y' = x := by
    rcases List.mem_append.1 hmem with hm | hm
    · exact (hin y' hm).elim
    · rcases List.mem_cons.1 hm with hm | hm
      · exact (Prod.mk.inj hm).1
      · have hm : p' ∈ r.map Prod.snd := List.mem_map_of_mem hm
        exact ((List.nodup_cons.1 hnr).1 hm).elim
  subst hxy
  simpa using List.find?_eq_none.1 hl (y', q) hq

/-- Three declarations of one name are two errors, one at each of the later two, and the
program sees the first. -/
example : let at_ := fun n => (⟨[109], n⟩ : Place)
    twice [] [("a", at_ 1), ("b", at_ 2), ("a", at_ 3), ("a", at_ 4)] = [at_ 3, at_ 4] ∧
      seenDecl [("a", at_ 1), ("b", at_ 2), ("a", at_ 3), ("a", at_ 4)] "a" = some (at_ 1) := by
  decide

/-! ## The order of a program's diagnostics -/

/-- What conformance compares of a diagnostic, with the position in the line's place
(conformance.observables). -/
structure Observed where
  place : Place
  code : Nat
  deriving DecidableEq, Repr

/-- The order in which a command writes them: by file, by place, then by code. -/
def Observed.le (a b : Observed) : Bool :=
  if a.place = b.place then a.code ≤ b.code else a.place.le b.place

theorem Observed.le_total (a b : Observed) : (a.le b || b.le a) = true := by
  by_cases h : a.place = b.place
  · simp only [Observed.le, h, ite_true, Bool.or_eq_true, decide_eq_true_eq]; omega
  · have h' : ¬b.place = a.place := fun h' => h h'.symm
    simp only [Observed.le, h, h', ite_false, Bool.or_eq_true]
    exact Place.le_total _ _

theorem Observed.le_antisymm {a b : Observed} (h : a.le b = true) (h' : b.le a = true) : a = b := by
  obtain ⟨p, c⟩ := a
  obtain ⟨q, d⟩ := b
  by_cases hp : p = q
  · subst hp
    simp only [Observed.le, ite_true, decide_eq_true_eq] at h h'
    rw [Nat.le_antisymm h h']
  · have hq : ¬q = p := fun h => hp h.symm
    simp only [Observed.le, hp, hq, ite_false] at h h'
    exact absurd (Place.le_antisymm h h') hp

theorem Observed.le_trans (a b c : Observed) (h : a.le b = true) (h' : b.le c = true) :
    a.le c = true := by
  obtain ⟨p, i⟩ := a
  obtain ⟨q, j⟩ := b
  obtain ⟨r, k⟩ := c
  by_cases hp : p = q
  · subst hp
    by_cases hq : p = r
    · subst hq
      simp only [Observed.le, ite_true, decide_eq_true_eq] at *
      omega
    · simpa [Observed.le, hq] using h'
  · by_cases hq : q = r
    · subst hq; simpa [Observed.le, hp] using h
    · simp only [Observed.le, hp, hq, ite_false] at h h'
      have h3 := Place.le_trans h h'
      by_cases hr : p = r
      · subst hr; exact absurd (Place.le_antisymm h h') hp
      · simpa [Observed.le, hr] using h3

/-- **The order of a program's diagnostics doesn't depend on the order of checking**: two runs
that find the same diagnostics, in any order, write one list. -/
theorem sorted_unique {ds es : List Observed} (h : ds.Perm es) :
    ds.mergeSort Observed.le = es.mergeSort Observed.le := by
  refine List.Perm.eq_of_pairwise (le := fun a b => Observed.le a b = true)
    (fun a b _ _ => Observed.le_antisymm)
    (List.pairwise_mergeSort (le := Observed.le) Observed.le_trans Observed.le_total ds)
    (List.pairwise_mergeSort (le := Observed.le) Observed.le_trans Observed.le_total es) ?_
  exact ((List.mergeSort_perm ds _).trans h).trans (List.mergeSort_perm es _).symm

end Stilt.Recovery
