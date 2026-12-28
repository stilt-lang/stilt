import Stilt.Library.Json.Floats
import Stilt.Library.Json.Parts

/-!
# From a value to text, and back

`to_text(x)` is `render(to_value(x))`, and `from_text(text)` is `from_value(parse(text))`
(std.json-writing, std.json-reading). `text_returns` proves that `from_text(to_text(x))` is `x`
where `from_value(to_value(x))` is and `to_value(x)` nests at most 512 arrays and objects, which is
as many as `parse` reads. It rests on `Writes`: whatever a type writes has only numbers of JSON's
grammar, which each shape hands on from its parts.
-/

namespace Stilt.Library.Json

variable {T K V : Type}

/-! ## A value's numbers and its depth -/

mutual

/-- Every number in the value is of JSON's grammar. -/
def Numbers : Value → Prop
  | .number text => Number text
  | .array items => NumbersItems items
  | .object members => NumbersMembers members
  | _ => True

def NumbersItems : List Value → Prop
  | [] => True
  | v :: vs => Numbers v ∧ NumbersItems vs

def NumbersMembers : List (List Nat × Value) → Prop
  | [] => True
  | (_, v) :: ms => Numbers v ∧ NumbersMembers ms

end

mutual

/-- How many arrays and objects of the value are inside one another, at most. -/
def nesting : Value → Nat
  | .array items => nestingItems items + 1
  | .object members => nestingMembers members + 1
  | _ => 0

def nestingItems : List Value → Nat
  | [] => 0
  | v :: vs => max (nesting v) (nestingItems vs)

def nestingMembers : List (List Nat × Value) → Nat
  | [] => 0
  | (_, v) :: ms => max (nesting v) (nestingMembers ms)

end

mutual

theorem fine_iff (n : Nat) : ∀ v, Fine n v ↔ Numbers v ∧ nesting v ≤ n
  | .null | .bool _ | .text _ => by simp [Fine, Numbers, nesting]
  | .number _ => by simp [Fine, Numbers, nesting]
  | .array items => by
    simp only [Fine, Numbers, nesting, fineItems_iff (n - 1) items]
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨h₂.1, by omega⟩
    · exact ⟨by omega, h₁, by omega⟩
  | .object members => by
    simp only [Fine, Numbers, nesting, fineMembers_iff (n - 1) members]
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨h₂.1, by omega⟩
    · exact ⟨by omega, h₁, by omega⟩

theorem fineItems_iff (n : Nat) : ∀ vs, FineItems n vs ↔ NumbersItems vs ∧ nestingItems vs ≤ n
  | [] => by simp [FineItems, NumbersItems, nestingItems]
  | v :: vs => by
    simp only [FineItems, NumbersItems, nestingItems, fine_iff n v, fineItems_iff n vs]
    grind

theorem fineMembers_iff (n : Nat) :
    ∀ ms, FineMembers n ms ↔ NumbersMembers ms ∧ nestingMembers ms ≤ n
  | [] => by simp [FineMembers, NumbersMembers, nestingMembers]
  | (_, v) :: ms => by
    simp only [FineMembers, NumbersMembers, nestingMembers, fine_iff n v, fineMembers_iff n ms]
    grind

end

/-! ## What each shape writes -/

/-- What the type writes for `x`, wherever it is, has only numbers of JSON's grammar. -/
def Writes (c : Json T) (x : T) : Prop := ∀ path v, c.write path x = .ok v → Numbers v

/-- An integer's decimal text is a number of JSON's: it has no zero before another digit. -/
theorem number_int (n : Int) : Number (intText n) := by
  have whole : ∀ m : Nat, Whole ((Text.digits m).map Char.toNat) := by
    intro m
    have hd : Digits ((Text.digits m).map Char.toNat) :=
      ⟨by simp [Text.digits, Nat.toDigits_ne_nil], fun b hb => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        exact toNat_digit (Text.isDigit_digits hc)⟩
    by_cases h0 : m = 0
    · subst h0; exact .inl (by decide)
    · refine .inr ⟨hd, fun h => h0 (Coverage.shown_canonical m ?_)⟩
      rw [Nat.toList_repr]
      rw [List.head?_map] at h
      obtain ⟨c, hc, h48⟩ := Option.map_eq_some_iff.1 h
      rw [show c = '0' from Char.toNat_inj.1 h48] at hc
      exact hc
  unfold intText
  split
  · exact ⟨[45], _, [], [], .inr rfl, whole n.natAbs, .inl rfl, .inl rfl, by simp⟩
  · exact ⟨[], _, [], [], .inl rfl, whole n.natAbs, .inl rfl, .inl rfl, by simp⟩

theorem int_writes (k : IntTy) (name : String) (n : Int) : Writes (int k name) n :=
  fun _ _ h => by cases h; exact number_int n

theorem floats_writes (t : FloatTy) (name : String) (b : Nat) : Writes (floatJson t name) b := by
  intro path v h
  rcases floats_write t name path b with ⟨w, hw, hn, _⟩ | ⟨_, m, hm⟩
  · rw [hw] at h; cases h; exact hn
  · rw [hm] at h; cases h

theorem bool_writes (b : Bool) : Writes bool b := fun _ _ h => by cases h; trivial
theorem str_writes (s : List Nat) : Writes str s := fun _ _ h => by cases h; trivial
theorem unit_writes : Writes unit' () := fun _ _ h => by cases h; trivial

theorem option_writes {c : Json T} {name : String} {x : Option T} (h : ∀ y ∈ x, Writes c y) :
    Writes (option c name) x := by
  intro path v hv
  cases x with
  | none => cases hv; trivial
  | some y => exact h y rfl path v hv

theorem elements_writes {c : Json T} {path : List Nat} {i : Nat} {xs : List T} {vs : List Value}
    (h : elements c path i xs = .ok vs) (hx : ∀ x ∈ xs, Writes c x) : NumbersItems vs := by
  induction xs generalizing i vs with
  | nil => cases h; trivial
  | cons x xs ih =>
    unfold elements at h
    obtain ⟨v, h1, h⟩ := bind_ok.1 h
    obtain ⟨us, h2, h⟩ := bind_ok.1 h
    cases h
    exact ⟨hx x (by simp) _ _ h1, ih h2 fun x h => hx x (by simp [h])⟩

theorem list_writes {c : Json T} {name : String} {xs : List T} (h : ∀ x ∈ xs, Writes c x) :
    Writes (list c name) xs := fun _ _ hv => by
  obtain ⟨vs, he, rfl⟩ := map_ok.1 hv
  exact elements_writes he h

theorem array_writes {c : Json T} {n : Nat} {name : String} {xs : List T}
    (h : ∀ x ∈ xs, Writes c x) : Writes (array' c n name) xs := fun _ _ hv => by
  obtain ⟨vs, he, rfl⟩ := map_ok.1 hv
  exact elements_writes he h

theorem set_writes [BEq T] {c : Json T} {name : String} {s : Set' T}
    (h : ∀ x ∈ Sets.toList s, Writes c x) : Writes (set c name) s := fun _ _ hv => by
  obtain ⟨vs, he, rfl⟩ := map_ok.1 hv
  exact elements_writes he h

theorem pair_writes {k : Json K} {v : Json V} {name : String} {p : K × V} (h1 : Writes k p.1)
    (h2 : Writes v p.2) : Writes (pair k v name) p := by
  intro path x hx
  obtain ⟨a, ha, hx⟩ := bind_ok.1 hx
  obtain ⟨b, hb, hx⟩ := bind_ok.1 hx
  cases hx
  exact ⟨h1 _ _ ha, h2 _ _ hb, trivial⟩

theorem members_writes {key : K → List Nat} {v : Json V} {path : List Nat} {es : List (K × V)}
    {ms : List (List Nat × Value)} (h : members key v path es = .ok ms)
    (hv : ∀ e ∈ es, Writes v e.2) : NumbersMembers ms := by
  induction es generalizing ms with
  | nil => cases h; trivial
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    unfold members at h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨us, h2, h⟩ := bind_ok.1 h
    cases h
    exact ⟨hv (a, b) (by simp) _ _ h1, ih h2 fun e h => hv e (by simp [h])⟩

theorem map_writes [BEq K] {k : Json K} {v : Json V} {pairName name : String} {m : Map K V}
    (hk : ∀ e ∈ Maps.entries m, Writes k e.1) (hv : ∀ e ∈ Maps.entries m, Writes v e.2) :
    Writes (map k v pairName name) m := by
  intro path x hx
  unfold map at hx
  dsimp only at hx
  split at hx
  · obtain ⟨ms, he, rfl⟩ := map_ok.1 hx
    exact members_writes he hv
  · obtain ⟨vs, he, rfl⟩ := map_ok.1 hx
    exact elements_writes he fun e he => pair_writes (hk e he) (hv e he)

/-- What each field writes has only numbers of JSON's grammar. -/
def Fields.Writes : {T : Type} → Fields T → T → Prop
  | _, .nil, _ => True
  | _, .cons _ c rest, (a, b) => Json.Writes c a ∧ rest.Writes b

theorem tuple_writes {fs : Fields T} {name : String} {x : T} (h : fs.Writes x) :
    Writes (tuple fs name) x := by
  have items : ∀ {T : Type} {fs : Fields T} {path : List Nat} {i : Nat} {x : T} {vs : List Value},
      fs.writeTuple path i x = .ok vs → fs.Writes x → NumbersItems vs := by
    intro T fs
    induction fs with
    | nil => intro _ _ _ _ h _; cases h; trivial
    | cons name c rest ih =>
      intro path i x vs h hx
      obtain ⟨a, b⟩ := x
      unfold Fields.writeTuple at h
      obtain ⟨v, h1, h⟩ := bind_ok.1 h
      obtain ⟨us, h2, h⟩ := bind_ok.1 h
      cases h
      exact ⟨hx.1 _ _ h1, ih h2 hx.2⟩
  intro path v hv
  obtain ⟨vs, he, rfl⟩ := map_ok.1 hv
  exact items he h

theorem record_writes {fs : Fields T} {name : String} {x : T} (h : fs.Writes x) :
    Writes (record fs name) x := by
  have members : ∀ {T : Type} {fs : Fields T} {path : List Nat} {x : T}
      {ms : List (List Nat × Value)},
      fs.writeRecord path x = .ok ms → fs.Writes x → NumbersMembers ms := by
    intro T fs
    induction fs with
    | nil => intro _ _ _ h _; cases h; trivial
    | cons name c rest ih =>
      intro path x ms h hx
      obtain ⟨a, b⟩ := x
      unfold Fields.writeRecord at h
      obtain ⟨v, h1, h⟩ := bind_ok.1 h
      obtain ⟨us, h2, h⟩ := bind_ok.1 h
      cases h
      exact ⟨hx.1 _ _ h1, ih h2 hx.2⟩
  intro path v hv
  obtain ⟨ms, he, rfl⟩ := map_ok.1 hv
  exact members he h

theorem variants_writes {cs : List (Case T)} {name : String} {x : T}
    (h : ∀ c ∈ cs, ∀ p, c.get x = some p → Writes c.payload p) :
    Writes (variants cs name) x := by
  have out : ∀ {cs : List (Case T)} {path : List Nat} {out v : Value},
      (∀ c ∈ cs, ∀ p, c.get x = some p → Writes c.payload p) → Numbers out →
      writeCases path x cs out = .ok v → Numbers v := by
    intro cs path
    induction cs with
    | nil => intro out v _ ho h; cases h; exact ho
    | cons c cs ih =>
      intro out v h ho hv
      have ih := fun out v => @ih out v fun c' h' => h c' (by simp [h'])
      unfold writeCases at hv
      split at hv
      · exact ih _ _ ho hv
      · rename_i p hp
        obtain ⟨u, hu, hv⟩ := bind_ok.1 hv
        refine ih _ _ ?_ hv
        have := h c (by simp) p hp _ _ hu
        split
        · trivial
        · exact ⟨this, trivial⟩
  exact fun path v hv => out (out := .null) h trivial hv

/-! ## A type's own impls -/

/-- **`to_value(x)` is `x.to_json()` for a type with an impl of `ToJson`**, at any path, which the
impl isn't given (std.json-writing). In a map's keys, that is the first element of an array of two,
even where the key's shape is `Str`. -/
theorem withToJson_write (c : Json T) (toJson : T → Except Panic Value) (path : List Nat) (x : T) :
    (c.withToJson toJson).write path x = toJson x ∧
      ∀ [BEq T] (v : Json V) (pairName name : String) (m : Map T V),
        (map (c.withToJson toJson) v pairName name).write path m =
          (elements (pair (c.withToJson toJson) v pairName) path 0 (Maps.entries m)).map .array :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

/-- **`from_value(v)` is `T.from_json(v)` for a type with an impl of `FromJson`**, whose error is
raised with the path that the impl gives (std.json-reading). -/
theorem withFromJson_read (c : Json T) (fromJson : Value → Except Failure T) (path : List Nat)
    (v : Value) : (c.withFromJson fromJson).read path v = fromJson v := rfl

/-- A type with both impls returns when `from_json` takes back what `to_json` gives, which the
language asks of no impl: std.json-reading promises it only for the types without. -/
theorem impls_return {c : Json T} {toJson : T → Except Panic Value}
    {fromJson : Value → Except Failure T} {x : T}
    (h : ∀ v, toJson x = .ok v → fromJson v = .ok x) :
    Returns ((c.withToJson toJson).withFromJson fromJson) x := fun _ v hv _ => h v hv

/-! ## Through text -/

/-- `"$"`, the path of the root. -/
def root : List Nat := [36]

/-- What `from_text` raises. -/
inductive Error where
  | syntax (line column : Nat)
  | failure (f : Failure)
  deriving DecidableEq, Repr

/-- `to_text(value)`. -/
def toText (c : Json T) (x : T) : Except Panic (List Nat) := (c.write root x).map render

/-- `from_text(text)`. -/
def fromText (c : Json T) (text : List Nat) : Except Error T :=
  match parse text with
  | .error (line, column) => .error (.syntax line column)
  | .ok v => (c.read root v).mapError .failure

/-- **`from_text(to_text(x))` is `x`** for a value that `from_value(to_value(x))` gives back, whose
JSON nests at most 512 arrays and objects (std.json-reading, std.json-writing, std.json-parsing). -/
theorem text_returns {c : Json T} {x : T} {v : Value} (hr : Returns c x) (hw : Writes c x)
    (hv : c.write root x = .ok v) (hd : nesting v ≤ 512) :
    toText c x = .ok (render v) ∧ fromText c (render v) = .ok x := by
  constructor
  · unfold toText; rw [hv]; rfl
  · unfold fromText
    rw [parse_render ((fine_iff 512 v).2 ⟨hw _ _ hv, hd⟩)]
    show (c.read root v).mapError _ = _
    rw [hr _ _ hv]; rfl

/-- **A JSON value keeps the text of its numbers and the order of its members** (std.json): two
values that `render` writes alike are equal, so `1.0` and `1`, or the same members in two orders,
stay apart in the text.

Missing from std.json: which types the four functions take (meta.types-without-shape), and the
tier of the module (meta.reflection-tier). -/
theorem render_injective {v w : Value} (hv : Fine 512 v) (hw : Fine 512 w)
    (h : render v = render w) : v = w := by
  have := parse_render hv
  rw [h, parse_render hw] at this
  cases this; rfl

/-- What `parse` gives nests at most 512 arrays and objects (std.json-parsing), so the bound of
`text_returns` is one that no reader of JSON text could do without. -/
theorem parse_nesting {text : List Nat} {v : Value} (h : parse text = .ok v) : nesting v ≤ 512 := by
  have h : parseBytes text = .ok v := by
    unfold parse at h
    cases hp : parseBytes text with
    | error r => rw [hp] at h; cases h
    | ok u => rw [hp] at h; cases h; rfl
  obtain ⟨a, b, c, _, hb, _, _⟩ := parseBytes_ok.1 h
  have depth : ∀ {d : Nat} {item : Item} {w : List Nat}, Reads d item w → d ≤ 512 →
      match item with
      | .value v => d + nesting v ≤ 512
      | .elements vs => d + nestingItems vs ≤ 512
      | .members ms => d + nestingMembers ms ≤ 512 := by
    intro d item w hr
    induction hr <;> intro hd <;> simp only [nesting, nestingItems, nestingMembers] at * <;> omega
  have := depth hb (by omega)
  simpa using this

/-! ## Examples

The type `{ id: i64, tags: List<str>, ratio: f32 }`, an `Option` inside another, and a type whose
own impls write its number of seconds as text. -/

def sample : Json (Int × List (List Nat) × Nat × Unit) :=
  record (.cons (bytes "id") (int .i64 "i64") (.cons (bytes "tags") (list str "List<str>")
    (.cons (bytes "ratio") (floatJson .f32 "f32") .nil))) "Sample"

#guard toText sample (7, [bytes "x"], 0x3DCCCCCD, ()) =
  .ok (bytes "{\"id\":7,\"tags\":[\"x\"],\"ratio\":0.1}")
#guard fromText sample (bytes "{\"tags\": [], \"id\": 2, \"more\": 1, \"ratio\": 1e-1}") =
  .ok (2, [], 0x3DCCCCCD, ())
#guard fromText sample (bytes "{\"id\": 2}") = .error (.failure (.missing (bytes "$.tags")))
#guard fromText sample (bytes "{\"id\": 1, \"tags\": [\"a\", 3], \"id\": 2}") =
  .error (.failure (.mismatch (bytes "$.tags[1]") "str" (bytes "3")))
#guard fromText sample (bytes "{\"id\": 01}") = .error (.syntax 1 9)
#guard (toText sample (7, [], 0x7F800000, ())).toOption = none
#guard fromText (int .u8 "u8") (bytes "300") =
  .error (.failure (.mismatch (bytes "$") "u8" (bytes "300")))
#guard fromText (int .i8 "i8") (bytes "-0") = .ok 0
#guard fromText (int .i8 "i8") (bytes "-0.0") =
  .error (.failure (.mismatch (bytes "$") "i8" (bytes "-0.0")))
#guard fromText (option (option bool "Option<bool>") "Option<Option<bool>>") (bytes "null") =
  .ok none

def seconds : Json Int :=
  ((int .i64 "Seconds").withToJson fun n => .ok (.text (intText n))).withFromJson fun v =>
    match v with
    | .text t => match parseInt .i64 t with
      | some n => .ok n
      | none => .error (.mismatch (bytes "here") "seconds" t)
    | _ => .error (.mismatch (bytes "here") "seconds" [])

#guard toText (list seconds "List<Seconds>") [3, -1] = .ok (bytes "[\"3\",\"-1\"]")
#guard fromText (list seconds "List<Seconds>") (bytes "[\"3\", \"x\"]") =
  .error (.failure (.mismatch (bytes "here") "seconds" (bytes "x")))

end Stilt.Library.Json
