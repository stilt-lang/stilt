/-!
# One mistake in a manifest is one error

A dependency entry with an error still declares its name, so what the program writes through that
name isn't an error too (packages.manifests-with-errors). This file proves what that gives: when
one entry of a good program gets a mistake, the program has one more error, the entry's, however
many of its lines use the dependency (`one_more`), and mending the entry mends the program
(`mended`). A manifest that can't be read at all is one error as well (`unreadable`). If an
entry with an error declared nothing, one mistake would give an error for each use
(`dropped_cascades`).
-/

namespace Stilt.Names.Manifests

/-- An entry of `[dependencies]`: its name, and the error that it has, if any: E0600, E0601,
E0602 or another. -/
structure Entry where
  name : String
  error : Option Nat := none
  deriving DecidableEq, Repr

/-- A program: its manifest's entries, or `none` for a manifest that isn't TOML or whose
`[dependencies]` isn't a table, the packages that its own directories give, and the first name
of each path in its code that names a package. -/
structure Program where
  manifest : Option (List Entry)
  own : List String
  uses : List String
  deriving DecidableEq, Repr

/-- An error of the program. -/
inductive Error where
  /-- E0600, of the manifest as a whole. -/
  | manifest
  | entry (name : String) (code : Nat)
  /-- E0205, a module of no package. -/
  | unknown (name : String)
  deriving DecidableEq, Repr

/-- What a name of a package gives where code uses it. -/
inductive Meaning where
  | package
  /-- The error type, with no diagnostic. -/
  | errorType
  | unknown
  deriving DecidableEq, Repr

/-- The entry's name is declared whether or not it has an error, and a manifest that declares
nothing makes every name that nothing else gives the error type
(packages.manifests-with-errors). -/
def Program.meaning (p : Program) (x : String) : Meaning :=
  if x ∈ p.own then .package
  else match p.manifest with
    | none => .errorType
    | some es => match es.find? (·.name == x) with
      | some e => if e.error.isSome then .errorType else .package
      | none => .unknown

def Entry.errors (e : Entry) : List Error :=
  match e.error with
  | some c => [.entry e.name c]
  | none => []

/-- The errors of a program: its manifest's, then those of its paths. -/
def Program.errors (p : Program) : List Error :=
  (match p.manifest with
    | none => [.manifest]
    | some es => es.flatMap Entry.errors) ++
    p.uses.flatMap fun x => if p.meaning x = .unknown then [.unknown x] else []

/-- A name is declared: by a directory, or by an entry, with an error or not. -/
def Declared (p : Program) (es : List Entry) (x : String) : Prop :=
  x ∈ p.own ∨ x ∈ es.map (·.name)

theorem known_iff {p : Program} {es : List Entry} (h : p.manifest = some es) (x : String) :
    p.meaning x = .unknown ↔ ¬Declared p es x := by
  unfold Program.meaning Declared
  by_cases hx : x ∈ p.own
  · simp [hx]
  · simp only [hx, ite_false, h, false_or]
    cases hf : es.find? (·.name == x) with
    | none =>
        simp only [true_iff]
        intro hm
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        exact absurd (List.find?_eq_none.mp hf e he) (by simp)
    | some e =>
        have hm : x ∈ es.map (·.name) :=
          List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
        constructor
        · intro h
          dsimp only at h
          split at h <;> cases h
        · exact fun h => absurd hm h

/-- The errors of a program's paths depend on which names its manifest declares, and on nothing
else of the entries. -/
theorem path_errors {p q : Program} {es es' : List Entry} (h : p.manifest = some es)
    (h' : q.manifest = some es') (own : p.own = q.own) (uses : p.uses = q.uses)
    (names : es.map (·.name) = es'.map (·.name)) :
    (p.uses.flatMap fun x => if p.meaning x = .unknown then [Error.unknown x] else []) =
      q.uses.flatMap fun x => if q.meaning x = .unknown then [Error.unknown x] else [] := by
  rw [uses]
  congr 1
  funext x
  have : p.meaning x = .unknown ↔ q.meaning x = .unknown := by
    rw [known_iff h, known_iff h', Declared, Declared, own, names]
  simp [this]

/-- A mistake in one entry of a program adds one error, the entry's, and changes no other,
wherever the program uses the dependency and however often (packages.manifests-with-errors).

Missing from packages.manifests-with-errors: E0607 and E0608, which leave their entry's package
in the program, and what the error type then does. -/
theorem one_more {own uses : List String} {before after : List Entry} {x : String} (c : Nat) :
    ∃ as bs, (Program.mk (some (before ++ ⟨x, none⟩ :: after)) own uses).errors = as ++ bs ∧
      (Program.mk (some (before ++ ⟨x, some c⟩ :: after)) own uses).errors =
        as ++ .entry x c :: bs := by
  refine ⟨before.flatMap Entry.errors, after.flatMap Entry.errors ++ uses.flatMap fun y =>
    if (Program.mk (some (before ++ ⟨x, none⟩ :: after)) own uses).meaning y = .unknown then
      [.unknown y] else [], ?_, ?_⟩
  · simp only [Program.errors, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rfl
  · simp only [Program.errors, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    exact congrArg (fun l => before.flatMap Entry.errors ++
        Error.entry x c :: (after.flatMap Entry.errors ++ l))
      (path_errors (p := ⟨some (before ++ ⟨x, some c⟩ :: after), own, uses⟩)
        (q := ⟨some (before ++ ⟨x, none⟩ :: after), own, uses⟩) rfl rfl rfl rfl (by simp))

/-- So a program whose one error is its entry's has none once the entry is mended. -/
theorem mended {own uses : List String} {before after : List Entry} {x : String} {c : Nat}
    (h : (Program.mk (some (before ++ ⟨x, some c⟩ :: after)) own uses).errors = [.entry x c]) :
    (Program.mk (some (before ++ ⟨x, none⟩ :: after)) own uses).errors = [] := by
  obtain ⟨as, bs, hb, ha⟩ := one_more (own := own) (uses := uses) (before := before)
    (after := after) (x := x) c
  rw [ha] at h
  have := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  rw [hb, List.eq_nil_of_length_eq_zero (by omega : as.length = 0),
    List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
  rfl

/-- A manifest that can't be read is one error, whatever the program uses
(packages.manifests-with-errors). -/
theorem unreadable (own uses : List String) :
    (Program.mk none own uses).errors = [.manifest] := by
  have : ∀ x, (Program.mk none own uses).meaning x ≠ .unknown := by
    intro x
    unfold Program.meaning
    split <;> simp
  simp [Program.errors, this]

/-- With an entry that declares nothing when it has an error, a program of three uses would have
four errors for one mistake. -/
theorem dropped_cascades :
    (Program.mk (some [⟨"orders", some 600⟩]) [] ["orders", "orders", "orders"]).errors =
        [.entry "orders" 600] ∧
      (Program.mk (some []) [] ["orders", "orders", "orders"]).errors =
        [.unknown "orders", .unknown "orders", .unknown "orders"] := by decide

end Stilt.Names.Manifests
