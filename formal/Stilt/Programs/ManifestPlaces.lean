import Stilt.Programs.Manifest

/-!
# Where a manifest's errors are, and the edition it gives

`errors_placed`: each E0600 of a manifest is at a key that the document holds. `edition_known`: the
edition that a package's files are read with is one that the toolchain has. The examples at the end
are the entries and keys that a manifest may hold, and some that it may not.
-/

namespace Stilt.Names.Manifest

/-! ## Where the errors are -/

/-- What stands at a path of keys. -/
def at? : Toml → List String → Option Toml
  | v, [] => some v
  | .table kvs, k :: ks => (kvs.find? (·.1 == k)).bind fun kv => at? kv.2 ks
  | _, _ :: _ => none

theorem tableErrors_placed {around : List String} {forms : Forms} {kvs : Table} {e : Place}
    (he : e ∈ tableErrors around forms kvs) : ∃ kv ∈ kvs, e.path = around ++ [kv.1] := by
  obtain ⟨kv, hkv, h⟩ := List.mem_filterMap.1 he
  refine ⟨kv, hkv, ?_⟩
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl

theorem at?_key {kvs : Table} (h : kvs.Once) {kv : String × Toml} (hkv : kv ∈ kvs)
    (ks : List String) : at? (.table kvs) (kv.1 :: ks) = at? kv.2 ks := by
  have hf : kvs.find? (·.1 == kv.1) = some kv := by
    induction kvs with
    | nil => cases hkv
    | cons c kvs ih =>
      simp only [Table.Once, List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.1 hkv with rfl | hm
      · simp
      · have : (c.1 == kv.1) = false := by
          simpa using fun hc : c.1 = kv.1 => h.1 (hc ▸ List.mem_map_of_mem hm)
        rw [List.find?_cons, this]
        exact ih h.2 hm
  simp [at?, hf]

/-- **Each error of a manifest is at a key that the manifest holds**
(packages.manifest-diagnostics): that of the entry which has it, or of the value inside it that has
another form. So its place leads to the line to correct.

Missing from packages.manifest-diagnostics: the line and the column of a key, and the first
character from which no TOML document can go on. -/
theorem errors_placed {editions : List String} {doc : Table} (h : Once doc) {e : Place}
    (he : e ∈ errors editions doc) : e.path ≠ [] ∧ (at? (.table doc) e.path).isSome := by
  obtain ⟨kv, hkv, he⟩ := List.mem_flatMap.1 he
  have top : ∀ ks, at? (.table doc) (kv.1 :: ks) = at? kv.2 ks := at?_key h.1 hkv
  have inside := h.2 kv hkv
  obtain ⟨k, v⟩ := kv
  simp only at he top inside
  split at he
  · rename_i hk
    subst hk
    cases v with
    | table kvs =>
      obtain ⟨c, hc, hp⟩ := tableErrors_placed he
      rw [hp]
      refine ⟨nofun, ?_⟩
      show (at? (.table doc) ("package" :: [c.1])).isSome = true
      rw [top, at?_key (inside kvs rfl).1 hc]
      rfl
    | _ =>
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨nofun, by rw [top]; rfl⟩
  · split at he
    · rename_i hk
      subst hk
      cases v with
      | table es =>
        obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
        have entry : ∀ ks, at? (.table doc) ("dependencies" :: x.1 :: ks) = at? x.2 ks := by
          intro ks
          rw [top, at?_key (inside es rfl).1 hx]
        have once := (inside es rfl).2 x hx
        obtain ⟨n, w⟩ := x
        cases w with
        | table ks =>
          simp only [entryErrors, List.mem_append] at he
          rcases he with he | he
          · obtain ⟨c, hc, hp⟩ := tableErrors_placed he
            rw [hp]
            refine ⟨nofun, ?_⟩
            show (at? (.table doc) ("dependencies" :: n :: [c.1])).isSome = true
            rw [entry, at?_key (once ks rfl) hc]
            rfl
          · split at he
            · cases he
            · simp only [List.mem_singleton] at he
              subst he
              exact ⟨nofun, by rw [entry]; rfl⟩
        | _ =>
          simp only [entryErrors, List.mem_singleton] at he
          subst he
          exact ⟨nofun, by rw [entry]; rfl⟩
      | _ =>
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨nofun, by rw [top]; rfl⟩
    · simp only [List.mem_singleton] at he
      subst he
      exact ⟨nofun, by rw [top]; rfl⟩

/-! ## The edition -/

/-- **A package's edition is one of the editions** (editions.edition): the first when its manifest
names none, when the manifest is empty and when there is none, and otherwise the one that it
names. Any other is E0600, so no file is read with an edition that the toolchain doesn't have. -/
theorem edition_known {first : String} {more : List String} {doc : Table} {m : Manifest}
    (h : read (first :: more) doc = some m) : editionOf first (some m) ∈ first :: more := by
  simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, _, ⟨name, edition, link⟩, hp, _, _, h⟩ := h
  cases h
  simp only [editionOf, Option.bind_some]
  unfold field at hp
  split at hp
  · cases hp; exact List.mem_cons_self
  · rename_i v _
    cases v with
    | table kvs =>
      simp only [readPackage, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hp
      obtain ⟨_, _, _, _, e, he, _, _, hp⟩ := hp
      cases hp
      unfold field at he
      split at he
      · cases he; exact List.mem_cons_self
      · obtain ⟨s, _, he⟩ := Option.bind_eq_some_iff.1 he
        split at he
        · rename_i hc
          cases he
          simpa using hc
        · cases he
    | _ => cases hp

/-- No manifest, and an empty one, which has no name and no dependencies (packages.manifest). -/
example : editionOf "2027" none = "2027" ∧ (read ["2027"] []) = some {} ∧
    editionOf "2027" (some {}) = "2027" := ⟨rfl, rfl, rfl⟩

private def entry (kvs : Table) : Table := [("dependencies", .table [("json", .table kvs)])]

/-- The entries that a manifest may hold, and the combinations that it may not: a directory and a
repository, neither, a version or a hash of a directory, and a hash without its version. -/
example :
    let from_ := ("from", Toml.str "h.org/json")
    let path := ("path", Toml.str "../json")
    let version := ("version", Toml.str "1.10.0")
    let hash := ("hash", Toml.str ("b3:" ++ String.ofList (List.replicate 64 'a')))
    ([[path], [from_], [version, from_], [from_, version, hash]].all fun e =>
        errors ["2027"] (entry e) == []) ∧
      ([[path, from_], [], [path, version], [path, hash], [from_, hash]].all fun e =>
        errors ["2027"] (entry e) == [⟨["dependencies", "json"], false⟩]) := by decide +kernel

/-- A table and keys that no manifest has, a version with a leading zero, a name that no module
could have, an edition that isn't one, a capability beside `io`, and a value that isn't a table. -/
example : errors ["2027"] [("tool", .table []), ("package", .table [("name", .str "main"),
      ("edition", .str "2026"), ("link", .list [.str "z", .str "a b"]), ("authors", .list [])]),
      ("dependencies", .table [("json", .table [("from", .str "h.org/json"),
        ("version", .str "1.02.0"), ("may", .list [.str "io", .str "fs"]),
        ("branch", .str "main")]), ("csv", .str "1.0.0")])] =
    [⟨["tool"], false⟩, ⟨["package", "name"], true⟩, ⟨["package", "edition"], true⟩,
      ⟨["package", "link"], true⟩, ⟨["package", "authors"], false⟩,
      ⟨["dependencies", "json", "version"], true⟩, ⟨["dependencies", "json", "may"], true⟩,
      ⟨["dependencies", "json", "branch"], false⟩, ⟨["dependencies", "csv"], true⟩] := by
  decide +kernel

end Stilt.Names.Manifest
