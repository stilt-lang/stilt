import Stilt.Names.Grants
import Stilt.Names.Modules
import Stilt.Names.Numbers

/-!
# What a manifest may hold

`stilt.toml` is a TOML document with two tables, whose keys and values have the forms that chapter 4
gives. Two readings of it are here, written apart. `errors` is the checker's: the place of each
E0600, at the key or at the value that it is about. `read` is what the toolchain does with a
manifest: it takes the package's name, its edition, its libraries and its dependencies from it.

`read_iff` proves that they agree: `read` gives a manifest exactly when `errors` finds nothing. So
no accepted manifest holds a key that is ignored, or two keys of which one wins, and no
manifest that the toolchain could use is refused. `Stilt.Programs.ManifestPlaces` proves where the
errors are.

TOML itself is outside the model: a text that isn't TOML 1.0 has no document.
-/

namespace Stilt.Names.Manifest

/-- A value of a TOML document. A number, a Boolean and a date are `other`: no key of a manifest
takes one. -/
inductive Toml where
  | str (s : String)
  | list (vs : List Toml)
  | table (kvs : List (String × Toml))
  | other

/-- The keys of a table, which TOML gives each once. -/
abbrev Table := List (String × Toml)

def Table.Once (kvs : Table) : Prop := (kvs.map Prod.fst).Nodup

/-! ## The forms of values -/

def isStr (ok : String → Bool) : Toml → Bool
  | .str s => ok s
  | _ => false

def isVersion (s : String) : Bool := (Version.parse s.toList).isSome

/-- A content hash: `b3:` and 64 lowercase hexadecimal digits (packages.dependencies). -/
def isHash (s : String) : Bool :=
  match s.toList with
  | 'b' :: '3' :: ':' :: ds => ds.length == 64 && ds.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  | _ => false

/-- The text of a grant in a `may` (packages.grants). -/
def grantText : Grant → String
  | .io => "io" | .unsafeCode => "unsafe"
  | .cap .fs => "fs" | .cap .net => "net" | .cap .clock => "clock" | .cap .env => "env"
  | .cap .console => "console" | .cap .rand => "rand" | .cap .spawn => "spawn"
  | .cap .exec => "exec"

def grants : List Grant := .io :: .unsafeCode :: Capability.all.map .cap

/-- The grant that a string names. -/
def grant? (s : String) : Option Grant := grants.find? (grantText · == s)

def mayOf : Toml → Option (List Grant)
  | .list vs => (vs.mapM fun v : Toml => match v with
      | .str s => grant? s
      | _ => none).bind fun gs => if mayOk gs then some gs else none
  | _ => none

/-- The name of a C library that the linker takes (c.linking). -/
def libraryOk (s : String) : Bool :=
  !s.toList.isEmpty && s.toList.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.'

def linkOf : Toml → Option (List String)
  | .list vs => vs.mapM fun v : Toml => match v with
      | .str s => if libraryOk s then some s else none
      | _ => none
  | _ => none

/-! ## The errors -/

/-- Where an E0600 is: at a key, by the names of the tables around it and its own, or at its value
(packages.manifest-diagnostics). -/
structure Place where
  path : List String
  value : Bool
  deriving DecidableEq, Repr

/-- The forms that the keys of a table may have. -/
abbrev Forms := List (String × (Toml → Bool))

/-- A key that the table doesn't have is an error at the key, and a value of another form one at the
value. -/
def tableErrors (around : List String) (forms : Forms) (kvs : Table) : List Place :=
  kvs.filterMap fun kv => match forms.lookup kv.1 with
    | none => some ⟨around ++ [kv.1], false⟩
    | some ok => if ok kv.2 then none else some ⟨around ++ [kv.1], true⟩

/-- The keys of `[package]` (packages.package-table), `editions` being the editions that a manifest
may name (editions.edition). -/
def packageForms (editions : List String) : Forms :=
  [("name", isStr packageNameOk), ("edition", isStr editions.contains),
    ("link", fun v => (linkOf v).isSome)]

/-- The keys of a dependency's entry (packages.dependencies). -/
def entryForms : Forms :=
  [("path", isStr fun _ => true), ("from", isStr fun _ => true), ("version", isStr isVersion),
    ("hash", isStr isHash), ("may", fun v => (mayOf v).isSome)]

def Table.has (kvs : Table) (k : String) : Bool := (kvs.lookup k).isSome

/-- The keys that go together: `path` or `from`, `version` with `from`, and `hash` with
`version`. -/
def together (kvs : Table) : Bool :=
  (kvs.has "path" != kvs.has "from") && (!kvs.has "version" || kvs.has "from") &&
    (!kvs.has "hash" || kvs.has "version")

/-- The errors of the entry of the dependency `x`: a combination of keys that none allows is at the
entry's key. -/
def entryErrors (x : String) : Toml → List Place
  | .table kvs => tableErrors ["dependencies", x] entryForms kvs ++
      if together kvs then [] else [⟨["dependencies", x], false⟩]
  | _ => [⟨["dependencies", x], true⟩]

/-- The errors of a manifest (packages.manifest). -/
def errors (editions : List String) (doc : Table) : List Place :=
  doc.flatMap fun kv =>
    if kv.1 = "package" then match kv.2 with
      | .table kvs => tableErrors ["package"] (packageForms editions) kvs
      | _ => [⟨["package"], true⟩]
    else if kv.1 = "dependencies" then match kv.2 with
      | .table es => es.flatMap fun e => entryErrors e.1 e.2
      | _ => [⟨["dependencies"], true⟩]
    else [⟨[kv.1], false⟩]

/-! ## What the toolchain reads -/

/-- Where a dependency comes from: a directory, or a repository, at its highest version, at one, or
at one whose content is known. -/
inductive Source where
  | path (dir : String)
  | newest (repo : String)
  | version (repo : String) (v : Version)
  | hashed (repo : String) (v : Version) (hash : String)
  deriving DecidableEq, Repr

structure Dependency where
  source : Source
  may : List Grant := []
  deriving DecidableEq, Repr

structure Manifest where
  name : Option String := none
  /-- The edition that it names, if it names one. -/
  edition : Option String := none
  link : List String := []
  dependencies : List (String × Dependency) := []
  deriving DecidableEq, Repr

/-- The edition that a package's files are read with: the first when its manifest names none, or
when there is no manifest (editions.edition). -/
def editionOf (first : String) (m : Option Manifest) : String := (m.bind (·.edition)).getD first

/-- A key that may be absent: its value read, or nothing when it is of another form. -/
def field {α : Type} (kvs : Table) (k : String) (absent : α) (of : Toml → Option α) : Option α :=
  match kvs.lookup k with
  | none => some absent
  | some v => of v

def str? : Toml → Option String
  | .str s => some s
  | _ => none

/-- An entry, read. -/
def readEntry : Toml → Option Dependency
  | .table kvs => do
    guard (kvs.all fun kv => (entryForms.lookup kv.1).isSome)
    let may ← field kvs "may" [] mayOf
    match kvs.lookup "path", kvs.lookup "from", kvs.lookup "version", kvs.lookup "hash" with
    | some p, none, none, none => pure ⟨.path (← str? p), may⟩
    | none, some r, none, none => pure ⟨.newest (← str? r), may⟩
    | none, some r, some v, none =>
      pure ⟨.version (← str? r) (← Version.parse (← str? v).toList), may⟩
    | none, some r, some v, some h => do
      let h ← str? h
      guard (isHash h)
      pure ⟨.hashed (← str? r) (← Version.parse (← str? v).toList) h, may⟩
    | _, _, _, _ => none
  | _ => none

/-- `[package]`, read. -/
def readPackage (editions : List String) :
    Toml → Option (Option String × Option String × List String)
  | .table kvs => do
    guard (kvs.all fun kv => ((packageForms editions).lookup kv.1).isSome)
    let ok (p : String → Bool) (v : Toml) : Option (Option String) :=
      (str? v).bind fun s => if p s then some (some s) else none
    pure (← field kvs "name" none (ok packageNameOk),
      ← field kvs "edition" none (ok editions.contains), ← field kvs "link" [] linkOf)
  | _ => none

/-- A manifest, read from its document. -/
def read (editions : List String) (doc : Table) : Option Manifest := do
  guard (doc.all fun kv => kv.1 = "package" || kv.1 = "dependencies")
  let (name, edition, link) ← field doc "package" (none, none, []) (readPackage editions)
  let deps ← field doc "dependencies" [] fun
    | .table es => es.mapM fun e => (readEntry e.2).map (e.1, ·)
    | _ => none
  pure ⟨name, edition, link, deps⟩

/-! ## The two agree -/

theorem mem_iff_lookup {β : Type} {l : List (String × β)} (h : (l.map Prod.fst).Nodup) {k : String}
    {v : β} : (k, v) ∈ l ↔ l.lookup k = some v := by
  induction l with
  | nil => simp
  | cons kv l ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hk : k = k'
    · subst hk
      simp only [List.mem_cons, Prod.mk.injEq, true_and, List.lookup_cons, BEq.rfl,
        Option.some.injEq]
      constructor
      · rintro (rfl | hm)
        · rfl
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) hm) h.1
      · exact fun h => .inl h.symm
    · have : (k == k') = false := by simpa using hk
      simp only [List.mem_cons, Prod.mk.injEq, hk, false_and, false_or, List.lookup_cons, this]
      exact ih h.2

/-- A table has no error exactly when each of its keys is known and each value has the form of its
key. -/
theorem tableErrors_nil {around : List String} {forms : Forms} {kvs : Table}
    (hf : (forms.map Prod.fst).Nodup) (h : kvs.Once) : tableErrors around forms kvs = [] ↔
      (∀ kv ∈ kvs, (forms.lookup kv.1).isSome) ∧
        ∀ f ∈ forms, ∀ v, kvs.lookup f.1 = some v → f.2 v = true := by
  have each : tableErrors around forms kvs = [] ↔
      ∀ kv ∈ kvs, ∃ ok, forms.lookup kv.1 = some ok ∧ ok kv.2 = true := by
    simp only [tableErrors, List.filterMap_eq_nil_iff]
    refine forall₂_congr fun kv _ => ?_
    cases forms.lookup kv.1 with
    | none => simp
    | some ok => cases h : ok kv.2 <;> simp [h]
  rw [each]
  constructor
  · intro ha
    refine ⟨fun kv hkv => ?_, fun f hm v hv => ?_⟩
    · obtain ⟨ok, h1, _⟩ := ha kv hkv
      rw [h1]; rfl
    · obtain ⟨ok, h1, h2⟩ := ha (f.1, v) ((mem_iff_lookup h).2 hv)
      rw [(mem_iff_lookup hf).1 (show (f.1, f.2) ∈ forms from hm)] at h1
      cases h1
      exact h2
  · rintro ⟨h1, h2⟩ kv hkv
    obtain ⟨ok, hok⟩ := Option.isSome_iff_exists.1 (h1 kv hkv)
    exact ⟨ok, hok, h2 (kv.1, ok) ((mem_iff_lookup hf).2 hok) kv.2 ((mem_iff_lookup h).1 hkv)⟩

theorem isStr_eq (ok : String → Bool) (v : Toml) : isStr ok v = (str? v).any ok := by
  cases v <;> rfl

theorem field_isSome {α : Type} {kvs : Table} {k : String} {absent : α} {of : Toml → Option α} :
    (∀ v, kvs.lookup k = some v → (of v).isSome = true) ↔
      (field kvs k absent of).isSome = true := by
  unfold field
  cases kvs.lookup k <;> simp

theorem bind_isSome {α β : Type} {o : Option α} {f : α → Option β} (hf : ∀ a, (f a).isSome = true) :
    (o.bind f).isSome = o.isSome := by
  cases o <;> simp [hf]

theorem isVersion_eq (s : String) : isVersion s = (Version.parse s.toList).isSome := rfl

/-- **An entry has no error exactly when the toolchain can read it** (packages.dependencies). -/
theorem readEntry_iff {x : String} {v : Toml} (h : ∀ kvs, v = .table kvs → Table.Once kvs) :
    entryErrors x v = [] ↔ (readEntry v).isSome := by
  cases v with
  | table kvs =>
    have hc : (if together kvs then ([] : List Place) else [⟨["dependencies", x], false⟩]) = [] ↔
        together kvs = true := by
      cases together kvs <;> simp
    rw [entryErrors, List.append_eq_nil_iff, tableErrors_nil (by decide) (h kvs rfl), hc]
    simp only [readEntry, together, Table.has]
    by_cases hk : ∀ kv ∈ kvs, (entryForms.lookup kv.1).isSome = true
    · have hk' : (kvs.all fun kv => (entryForms.lookup kv.1).isSome) = true :=
        List.all_eq_true.2 hk
      simp only [hk', guard, ite_true, eq_true hk, true_and]
      simp only [entryForms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        isStr_eq, field_isSome (absent := ([] : List Grant))]
      generalize field kvs "may" [] mayOf = m
      generalize kvs.lookup "path" = p
      generalize kvs.lookup "from" = r
      generalize kvs.lookup "version" = w
      generalize kvs.lookup "hash" = d
      rcases p with _ | p <;> rcases r with _ | r <;> rcases w with _ | w <;>
        rcases d with _ | d <;> cases m <;> simp
      · cases str? r <;> simp
      · cases str? r <;> cases str? w <;> simp [isVersion_eq, bind_isSome]
      · cases str? d with
        | none => simp
        | some d =>
          cases str? r <;> cases str? w <;> cases h : isHash d <;>
            simp [isVersion_eq, h, failure, bind_isSome]
      · cases str? p <;> simp
    · have hk' : (kvs.all fun kv => (entryForms.lookup kv.1).isSome) = false := by
        simpa using hk
      simp only [hk', guard]
      constructor
      · exact fun h => absurd h.1.1 hk
      · intro h; cases h
  | str | list | other => simp [entryErrors, readEntry]

/-- `[package]` has no error exactly when the toolchain can read it (packages.package-table). -/
theorem readPackage_iff {editions : List String} {kvs : Table} (h : kvs.Once) :
    tableErrors ["package"] (packageForms editions) kvs = [] ↔
      (readPackage editions (.table kvs)).isSome := by
  have name : ∀ (p : String → Bool) (k : String), (∀ v, kvs.lookup k = some v → isStr p v = true) ↔
      (field kvs k none fun v => (str? v).bind fun s => if p s then some (some s) else none).isSome
        = true := by
    intro p k
    rw [← field_isSome]
    refine forall₂_congr fun v _ => ?_
    rw [isStr_eq]
    cases str? v with
    | none => simp
    | some s => cases h : p s <;> simp [h]
  rw [tableErrors_nil (by simp [packageForms]) h]
  simp only [readPackage]
  by_cases hk : ∀ kv ∈ kvs, ((packageForms editions).lookup kv.1).isSome = true
  · have hk' : (kvs.all fun kv => ((packageForms editions).lookup kv.1).isSome) = true :=
      List.all_eq_true.2 hk
    simp only [hk', guard, ite_true, eq_true hk, true_and]
    simp only [packageForms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      name, field_isSome (absent := ([] : List String))]
    generalize field kvs "name" _ _ = a
    generalize field kvs "edition" _ _ = b
    generalize field kvs "link" _ _ = c
    cases a <;> cases b <;> cases c <;> simp
  · have hk' : (kvs.all fun kv => ((packageForms editions).lookup kv.1).isSome) = false := by
      simpa using hk
    simp only [hk', guard]
    constructor
    · exact fun h => absurd h.1 hk
    · intro h; cases h

theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α},
    (l.mapM f).isSome = true ↔ ∀ a ∈ l, (f a).isSome = true
  | [] => by simp
  | a :: l => by
    rw [List.mapM_cons]
    have ih := mapM_isSome (f := f) (l := l)
    cases ha : f a <;> cases hl : l.mapM f <;> simp_all

/-- A document as TOML gives it: each of its tables has each key once. -/
def Once (doc : Table) : Prop :=
  doc.Once ∧ ∀ kv ∈ doc, ∀ kvs, kv.2 = .table kvs → Table.Once kvs ∧
    ∀ e ∈ kvs, ∀ ks, e.2 = .table ks → Table.Once ks

/-- The errors of the value of `[package]`. -/
def packageErrors (editions : List String) : Toml → List Place
  | .table kvs => tableErrors ["package"] (packageForms editions) kvs
  | _ => [⟨["package"], true⟩]

/-- The errors of the value of `[dependencies]`. -/
def dependencyErrors : Toml → List Place
  | .table es => es.flatMap fun e => entryErrors e.1 e.2
  | _ => [⟨["dependencies"], true⟩]

theorem errors_nil {editions : List String} {doc : Table} (h : doc.Once) :
    errors editions doc = [] ↔ (∀ kv ∈ doc, kv.1 = "package" ∨ kv.1 = "dependencies") ∧
      (∀ v, doc.lookup "package" = some v → packageErrors editions v = []) ∧
        ∀ v, doc.lookup "dependencies" = some v → dependencyErrors v = [] := by
  have each : errors editions doc = [] ↔ ∀ kv ∈ doc,
      (kv.1 = "package" ∨ kv.1 = "dependencies") ∧
        (kv.1 = "package" → packageErrors editions kv.2 = []) ∧
        (kv.1 = "dependencies" → dependencyErrors kv.2 = []) := by
    simp only [errors, List.flatMap_eq_nil_iff]
    refine forall₂_congr fun kv _ => ?_
    by_cases hp : kv.1 = "package"
    · simp only [hp, ite_true, true_or, true_and, forall_const,
        show ("package" = "dependencies") = False by decide, false_implies, and_true]
      cases kv.2 <;> simp [packageErrors]
    · by_cases hd : kv.1 = "dependencies"
      · simp only [hd, show ("dependencies" = "package") = False by decide, ite_false, ite_true,
          or_true, true_and, false_implies, forall_const]
        cases kv.2 <;> simp [dependencyErrors]
      · simp [hp, hd]
  rw [each]
  constructor
  · intro ha
    exact ⟨fun kv hkv => (ha kv hkv).1,
      fun v hv => (ha ("package", v) ((mem_iff_lookup h).2 hv)).2.1 rfl,
      fun v hv => (ha ("dependencies", v) ((mem_iff_lookup h).2 hv)).2.2 rfl⟩
  · rintro ⟨h1, h2, h3⟩ ⟨k, v⟩ hkv
    refine ⟨h1 _ hkv, ?_, ?_⟩
    · rintro rfl; exact h2 v ((mem_iff_lookup h).1 hkv)
    · rintro rfl; exact h3 v ((mem_iff_lookup h).1 hkv)

/-- **A manifest has no E0600 exactly when the toolchain can read it** (packages.manifest): every
key is one that the chapter gives (packages.package-table, packages.dependencies), every value has
its key's form, and the keys of each entry go together.

Missing from packages.manifest: the texts that aren't TOML 1.0.

Missing from packages.dependencies: the form of `from`, and the directory that `path` names. -/
theorem read_iff {editions : List String} {doc : Table} (h : Once doc) :
    errors editions doc = [] ↔ (read editions doc).isSome := by
  rw [errors_nil h.1]
  simp only [read]
  by_cases hk : ∀ kv ∈ doc, kv.1 = "package" ∨ kv.1 = "dependencies"
  · have hk' : (doc.all fun kv => decide (kv.1 = "package") || decide (kv.1 = "dependencies"))
        = true := List.all_eq_true.2 fun kv hkv => by simpa using hk kv hkv
    simp only [hk', guard, ite_true, eq_true hk, true_and]
    have hp : (∀ v, doc.lookup "package" = some v → packageErrors editions v = []) ↔
        (field doc "package" (none, none, []) (readPackage editions)).isSome = true := by
      rw [← field_isSome]
      refine forall₂_congr fun v hv => ?_
      cases v with
      | table kvs =>
        exact readPackage_iff (h.2 _ ((mem_iff_lookup h.1).2 hv) kvs rfl).1
      | _ => simp [packageErrors, readPackage]
    have hd : (∀ v, doc.lookup "dependencies" = some v → dependencyErrors v = []) ↔
        (field doc "dependencies" [] fun v => match v with
          | .table es => es.mapM fun e => (readEntry e.2).map (e.1, ·)
          | _ => none).isSome = true := by
      rw [← field_isSome]
      refine forall₂_congr fun v hv => ?_
      cases v with
      | table es =>
        simp only [dependencyErrors, List.flatMap_eq_nil_iff, mapM_isSome, Option.isSome_map]
        exact forall₂_congr fun e he =>
          readEntry_iff ((h.2 _ ((mem_iff_lookup h.1).2 hv) es rfl).2 e he)
      | _ => simp [dependencyErrors]
    rw [hp, hd]
    generalize field doc "package" _ _ = a
    generalize field doc "dependencies" _ _ = b
    cases a <;> cases b <;> simp
  · have hk' : (doc.all fun kv => decide (kv.1 = "package") || decide (kv.1 = "dependencies"))
        = false := by
      simpa [← not_or] using hk
    simp only [hk', guard]
    constructor
    · exact fun h => absurd h.1 hk
    · intro h; cases h

end Stilt.Names.Manifest
