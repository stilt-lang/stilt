import Stilt.Library.Json.Shapes

/-!
# Reading what was written

`from_value(to_value(x))` is `x` (std.json-reading). `Returns c x` says it of the value `x` of
a type whose JSON is `c`, and there is one theorem for each shape: when it holds of the parts,
it holds of the whole. The two exceptions of the paragraph show as hypotheses, a `Some(y)`
whose `y` doesn't write `null` and a map without a default.

A float returns when reading its text gives it back (`float_returns`). The arithmetic of floats
is not here, so that the text of each `f32` and `f64` does is a hypothesis.
-/

namespace Stilt.Library.Json

variable {T K V : Type}

/-- Where `x` is written, it is read back, whatever the paths. -/
def Returns (c : Json T) (x : T) : Prop :=
  ∀ path v, c.write path x = .ok v → ∀ path', c.read path' v = .ok x

/-! ## Shapes without parts -/

theorem toNat_isDigit {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h
  exact h

theorem intRead_intText (n : Int) : intRead (intText n) = n := by
  have back : ∀ m : Nat, (((Text.digits m).map Char.toNat).map Char.ofNat) = Text.digits m := by
    intro m
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (Text.digits m)]
    exact List.map_congr_left fun c _ => by simp [Char.ofNat_toNat]
  have size : ∀ m : Nat, digitsRead ((Text.digits m).map Char.toNat) = m :=
    fun m => by unfold digitsRead; rw [back, Text.read_digits]
  unfold intText
  by_cases h0 : n < 0
  · rw [ite_eq_left h0]
    show -digitsRead _ = n
    rw [size]; omega
  · rw [ite_eq_right h0]
    unfold intRead
    split
    · rename_i ds he
      have : (45 : Nat) ∈ (Text.digits n.natAbs).map Char.toNat := by rw [he]; simp
      obtain ⟨c, hc, h45⟩ := List.mem_map.1 this
      have := toNat_isDigit (Text.isDigit_digits hc)
      omega
    · rw [size]; omega

theorem parseInt_intText {k : IntTy} {n : Int} (h : k.Contains n) :
    parseInt k (intText n) = some n := by
  unfold parseInt
  rw [intRead_intText, ite_eq_left ⟨h, rfl⟩]

/-- No integer is written `-0`. -/
theorem unsigned_intText (n : Int) : unsigned (intText n) = intText n := by
  unfold unsigned
  split
  · rename_i h
    have h0 : n = 0 := by rw [← intRead_intText n, h]; decide
    subst h0
    exact absurd h (by decide)
  · rfl

/-- An integer of its type's range is written as its text, and read back (std.json-reading). -/
theorem int_returns (k : IntTy) (name : String) {n : Int} (h : k.Contains n) :
    Returns (int k name) n := by
  intro path v hv path'
  cases hv
  show (match parseInt k (unsigned (intText n)) with | some n => _ | none => _) = _
  rw [unsigned_intText, parseInt_intText h]

/-- An integer reads from the number that is its text, 0 from `-0` too, for every integer type,
and from no other JSON (std.json-reading). -/
theorem int_reads {k : IntTy} {name : String} {path : List Nat} {v : Value} {n : Int} :
    (int k name).read path v = .ok n ↔
      k.Contains n ∧ (v = .number (intText n) ∨ n = 0 ∧ v = .number [45, 48]) := by
  constructor
  · intro h
    cases v with
    | number text =>
      have h : (match parseInt k (unsigned text) with
        | some n => .ok n
        | none => wrong name path (.number text)) = Except.ok n := h
      split at h
      · rename_i m hm
        cases h
        unfold parseInt at hm
        split at hm
        · rename_i hc
          cases hm
          refine ⟨hc.1, ?_⟩
          by_cases ht : text = [45, 48]
          · subst ht; exact .inr ⟨by decide, rfl⟩
          · have hu : unsigned text = text := ite_eq_right ht
            rw [hu] at hc ⊢; exact .inl (by rw [hc.2])
        · cases hm
      · cases h
    | _ => cases h
  · rintro ⟨h, rfl | ⟨rfl, rfl⟩⟩
    · exact int_returns k name h [] _ rfl path
    · show (match parseInt k (unsigned [45, 48]) with | some n => _ | none => _) = _
      rw [show unsigned [45, 48] = intText 0 by decide, parseInt_intText h]

/-- A float returns when its type reads its text as the value it is (std.json-reading).

Missing from std.json-reading: a type's own `from_json`. -/
theorem float_returns {F : Type} {name : String} {text : F → Except String (List Nat)}
    {parse : List Nat → Option F} {x : F} (h : ∀ t, text x = .ok t → parse t = some x) :
    Returns (float name text parse) x := by
  intro path v hv path'
  have hv : (match text x with | .ok t => _ | .error t => _) = Except.ok v := hv
  cases ht : text x with
  | error t => rw [ht] at hv; cases hv
  | ok t =>
    rw [ht] at hv; cases hv
    show (match parse t with | some x => _ | none => _) = _
    rw [h t ht]

/-- A NaN or an infinity panics with the kind `explicit`, and the message names the path
(std.json-writing).

Missing from std.json-writing: a type's own `to_json`, and the digits of a float, which the
shape takes. -/
theorem float_panics {F : Type} {name : String} {text : F → Except String (List Nat)}
    {parse : List Nat → Option F} {x : F} {path : List Nat} {p : Panic} :
    (float name text parse).write path x = .error p ↔ ∃ t, text x = .error t ∧
      p = .explicit ("the float at " ++ String.ofList (path.map Char.ofNat) ++ " is " ++ t ++
        ", which JSON has no number for") := by
  show (match text x with | .ok t => _ | .error t => _) = _ ↔ _
  cases text x with
  | ok t => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => by cases h⟩
  | error t => exact ⟨fun h => ⟨t, rfl, by cases h; rfl⟩, fun ⟨_, h, h'⟩ => by cases h; rw [h']⟩

theorem bool_returns (b : Bool) : Returns bool b := fun _ _ h _ => by cases h; rfl
theorem str_returns (s : List Nat) : Returns str s := fun _ _ h _ => by cases h; rfl
theorem unit_returns : Returns unit' () := fun _ _ h _ => by cases h; rfl

/-! ## Options and lists -/

theorem none_returns (c : Json T) (name : String) : Returns (option c name) none :=
  fun _ _ h _ => by cases h; rfl

/-- A `Some(y)` returns unless `y` writes `null`, which reads as `None` (std.json-reading). -/
theorem some_returns {c : Json T} {name : String} {y : T} (h : Returns c y)
    (hn : ∀ path, c.write path y ≠ .ok .null) : Returns (option c name) (some y) := by
  intro path v hv path'
  have hv : c.write path y = .ok v := hv
  have := h path v hv path'
  cases v with
  | null => exact absurd hv (hn path)
  | _ => show Except.map some _ = _; rw [this]; rfl

theorem some_null {c : Json T} {name : String} {y : T} {path : List Nat}
    (h : c.write path y = .ok .null) (path' : List Nat) :
    ((option c name).write path (some y) >>= fun v => .ok ((option c name).read path' v)) =
      .ok (.ok none) := by
  show (c.write path y >>= _) = _
  rw [h]; rfl

theorem elements_ok {c : Json T} {path : List Nat} {i : Nat} {xs : List T} {vs : List Value}
    (h : elements c path i xs = .ok vs) (hx : ∀ x ∈ xs, Returns c x) (path' : List Nat) (j : Nat) :
    readAll c path' j vs = .ok xs ∧ vs.length = xs.length := by
  induction xs generalizing i j vs with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    unfold elements at h
    replace h := bind_ok.1 h
    obtain ⟨v, h1, h⟩ := h
    replace h := bind_ok.1 h
    obtain ⟨us, h2, h⟩ := h
    cases h
    obtain ⟨h3, h4⟩ := ih h2 (fun x hx' => hx x (by simp [hx'])) (j + 1)
    unfold readAll
    rw [hx x (by simp) _ _ h1, h3]
    exact ⟨rfl, by simp [h4]⟩

theorem list_returns {c : Json T} {name : String} {xs : List T} (h : ∀ x ∈ xs, Returns c x) :
    Returns (list c name) xs := by
  intro path v hv path'
  replace hv := map_ok.1 hv
  obtain ⟨vs, hv, rfl⟩ := hv
  exact (elements_ok hv h path' 0).1

theorem array_returns {c : Json T} {n : Nat} {name : String} {xs : List T} (hn : xs.length = n)
    (h : ∀ x ∈ xs, Returns c x) : Returns (array' c n name) xs := by
  intro path v hv path'
  replace hv := map_ok.1 hv
  obtain ⟨vs, hv, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := elements_ok hv h path' 0
  show (if vs.length = n then _ else _) = _
  rw [ite_eq_left (by omega)]; exact h1

/-! ## Maps and sets -/

section
variable [BEq K] [EquivBEq K]

theorem insertAll_fresh {pre es : List (K × V)} (d : Option V)
    (h : (pre ++ es).Pairwise fun a b => (a.1 == b.1) = false) :
    Maps.insertAll { entries := pre, default := d } es = { entries := pre ++ es, default := d } := by
  induction es generalizing pre with
  | nil => simp [Maps.insertAll]
  | cons e es ih =>
    have hp := List.pairwise_append.1 h
    have ha : ∀ x ∈ pre, (e.1 == x.1) = false := fun x hx => by
      have := hp.2.2 x hx e (by simp)
      rw [BEq.comm]; exact this
    have hs : Maps.insert { entries := pre, default := d } e.1 e.2 =
        { entries := pre ++ [e], default := d } := by
      unfold Maps.insert; rw [Maps.set_absent ha]
    unfold Maps.insertAll at ih ⊢
    rw [List.foldl_cons, hs, ih (by simpa using h)]; simp

/-- A map built from the entries of a map is that map, without its default. -/
theorem fromEntries_entries {m : Map K V} (h : Maps.Distinct m) :
    Maps.fromEntries (Maps.entries m) = { entries := m.entries, default := none } := by
  rw [Maps.entries_eq, Maps.fromEntries_eq]
  exact insertAll_fresh (pre := []) none h

omit [BEq K] [EquivBEq K] in
theorem pair_returns {k : Json K} {v : Json V} {name : String} {p : K × V} (h1 : Returns k p.1)
    (h2 : Returns v p.2) : Returns (pair k v name) p := by
  intro path x hx path'
  replace hx := bind_ok.1 hx
  obtain ⟨a, ha, hx⟩ := hx
  replace hx := bind_ok.1 hx
  obtain ⟨b, hb, hx⟩ := hx
  cases hx
  show (k.read _ a >>= fun a => v.read _ b >>= fun b => .ok (a, b)) = _
  rw [h1 _ _ ha]
  show (v.read _ b >>= fun b => .ok (p.1, b)) = _
  rw [h2 _ _ hb]; rfl

omit [BEq K] [EquivBEq K] in
theorem members_ok {k : Json K} {key : K → List Nat} {v : Json V} {path : List Nat}
    {es : List (K × V)} {ms : List (List Nat × Value)} (h : members key v path es = .ok ms)
    (hk : ∀ e ∈ es, ∀ path', k.read path' (.text (key e.1)) = .ok e.1)
    (hv : ∀ e ∈ es, Returns v e.2) (path' : List Nat) : readMembers k v path' ms = .ok es := by
  induction es generalizing ms with
  | nil => cases h; rfl
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    unfold members at h
    replace h := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := h
    replace h := bind_ok.1 h
    obtain ⟨us, h2, h⟩ := h
    cases h
    have h3 := ih h2 (fun e he => hk e (by simp [he])) fun e he => hv e (by simp [he])
    unfold readMembers
    rw [hk (a, b) (by simp) path']
    show (v.read _ y >>= _) = _
    rw [hv (a, b) (by simp) _ _ h1]
    show (readMembers k v path' us >>= _) = _
    rw [h3]; rfl

/-- A map returns with its entries in their order, and without its default. When the shape of
its keys is `Str`, it is written as an object (std.json-reading). -/
theorem map_returns {k : Json K} {v : Json V} {pairName name : String} {m : Map K V}
    (hd : Maps.Distinct m) (hk : ∀ e ∈ m.entries, Returns k e.1)
    (hkey : ∀ key, k.key = some key → ∀ x path, k.write path x = .ok (.text (key x)))
    (hv : ∀ e ∈ m.entries, Returns v e.2) (path : List Nat) (x : Value)
    (hx : (map k v pairName name).write path m = .ok x) (path' : List Nat) :
    (map k v pairName name).read path' x = .ok { entries := m.entries, default := none } := by
  have he := Maps.entries_eq m
  unfold map at hx ⊢
  dsimp only at hx ⊢
  cases hkk : k.key with
  | some key =>
    rw [hkk] at hx
    dsimp only at hx
    replace hx := map_ok.1 hx
    obtain ⟨ms, hx, rfl⟩ := hx
    dsimp only
    rw [members_ok hx (by
      rw [he]; exact fun e h path' => hk e h [] _ (hkey key hkk e.1 []) path') (by rw [he]; exact hv)]
    show Except.ok _ = _
    rw [fromEntries_entries hd]
  | none =>
    rw [hkk] at hx
    dsimp only at hx
    replace hx := map_ok.1 hx
    obtain ⟨vs, hx, rfl⟩ := hx
    dsimp only
    rw [(elements_ok hx (by
      rw [he]; exact fun e h => pair_returns (hk e h) (hv e h)) path' 0).1]
    show Except.ok _ = _
    rw [fromEntries_entries hd]

/-- A set returns with its elements in their order (std.json-reading). -/
theorem set_returns {c : Json K} {name : String} {s : Set' K} (hd : Sets.Distinct s)
    (hn : s.elements.default = none) (h : ∀ x ∈ Sets.toList s, Returns c x) :
    Returns (set c name) s := by
  intro path v hv path'
  replace hv := map_ok.1 hv
  obtain ⟨vs, hv, rfl⟩ := hv
  show Except.map Sets.fromList (readAll c path' 0 vs) = _
  rw [(elements_ok hv h path' 0).1]
  show Except.ok (Sets.fromList (Sets.toList s)) = _
  obtain ⟨⟨es, d⟩⟩ := s
  have hn : d = none := hn
  subst hn
  rw [Sets.fromList_eq]
  have ht : Sets.toList { elements := { entries := es, default := none } } = es.map Prod.fst :=
    Maps.keys_eq _
  have hu : (es.map Prod.fst).map (fun x => (x, ())) = es := by
    rw [List.map_map]; conv => rhs; rw [← List.map_id es]
    exact List.map_congr_left fun _ _ => rfl
  rw [ht, hu]
  have := fromEntries_entries (m := { entries := es, default := none }) hd
  rw [Maps.entries_eq, Maps.fromEntries_eq] at this
  rw [this]

end

end Stilt.Library.Json
