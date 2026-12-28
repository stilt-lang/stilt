import Stilt.Names.Editions

/-!
# `stilt migrate`

`stilt migrate` moves a package to the newest edition, one edition after the other
(editions.migrate). Each edition takes names from methods of `std` and gives them others
(`Stilt.Names.Editions`), so a use can change its meaning in two ways: its name is gone, or it
named a trait's method and is now that of a method of `std`. The impl may be a dependency's, which
keeps its own edition, where it is accepted, so no error tells of the second.

This file proves that what `migrate` writes names what the package's use did, whatever the renames
and the traits in scope (`migrate_keeps`), but for the calls that no rewrite keeps, which would name
something else (`refused_differs`), and with which `migrate` writes nothing. It then gives the
methods that edition 2028 renames, and checks that no method of their types has another's name.
-/

namespace Stilt.Names.Editions

/-- A use of a method as a package writes it. -/
inductive Use where
  /-- `x.m(…)` or `T.m`, for a type of `std`, and whether it can be written `Trait.m(x, …)`,
  as one that a macro writes can't. One in a key path can, in the closure that the path becomes. -/
  | plain (type x : String) (qualifies : Bool)
  /-- `Trait.m(x, …)`. -/
  | qualified (t m : String)
  deriving DecidableEq, Repr

/-- What a use names in a package of an edition, where `gives` holds, for a type and a name, the
trait in scope that has an impl with that name. No edition changes what `Trait.m` names
(traits.qualified-calls). -/
def Use.names (std : List StdFn) (gives : String → String → Option String) (edition : Nat) :
    Use → Callee
  | .plain type x _ => callee std edition (gives type x) type x
  | .qualified t m => .trait t m

/-- What `migrate` writes for a use, from an edition to a later one: the new name, for a method
whose name the later edition takes away, and `Trait.m(x, …)`, for a call of a trait's method that
the later edition would give to `std` (editions.migrate). -/
def step (std : List StdFn) (gives : String → String → Option String) (old new : Nat) :
    Use → Use
  | .qualified t m => .qualified t m
  | .plain type x q => match callee std old (gives type x) type x with
    | .trait t m =>
      if q ∧ callee std new (gives type x) type x ≠ .trait t m then .qualified t m
      else .plain type x q
    | _ => match lookup std old type x with
      | some (f, n) => if n ∈ f.live new then .plain type x q else .plain type (f.nameIn new) q
      | none => .plain type x q

/-- Whether a use stops `migrate`: a call of a trait's method that the later edition gives to `std`,
and that can't be written `Trait.m(x, …)` (editions.migrate). -/
def refused (std : List StdFn) (gives : String → String → Option String) (old new : Nat) :
    Use → Bool
  | .qualified _ _ => false
  | .plain type x q => match callee std old (gives type x) type x with
    | .trait t m => !q && callee std new (gives type x) type x ≠ .trait t m
    | _ => false

/-- One edition's step keeps what each use names. -/
theorem step_keeps {std : List StdFn} (h : Apart std) {gives : String → String → Option String}
    {old new : Nat} (hon : old ≤ new) {u : Use} (hu : u.names std gives old ≠ .none)
    (hr : refused std gives old new u = false) :
    (step std gives old new u).names std gives new = u.names std gives old := by
  cases u with
  | qualified t m => rfl
  | plain type x q =>
    simp only [Use.names] at hu ⊢
    cases hc : callee std old (gives type x) type x with
    | none => exact absurd hc hu
    | trait t m =>
      simp only [refused, hc] at hr
      by_cases hn : callee std new (gives type x) type x = .trait t m
      · simp [step, hc, hn]
      · cases q with
        | false => simp [hn] at hr
        | true => simp [step, hc, hn]
    | inherent type' first =>
      cases hl : lookup std old type x with
      | none => cases hg : gives type x <;> simp [callee, hl, hg] at hc
      | some p =>
        obtain ⟨f, n⟩ := p
        obtain ⟨hf, rfl, hn, rfl⟩ := lookup_some hl
        have hn' := (StdFn.mem_live.mp hn).1
        have own : gives f.type n.text = none ∨ n.first ≤ old := by
          cases hg : gives f.type n.text with
          | none => exact .inl rfl
          | some t =>
            refine .inr (Decidable.byContradiction fun ho => ?_)
            simp [callee, hl, hg, ho] at hc
        have hi : Callee.inherent type' first = .inherent f.type f.name.text := by
          rw [← hc]
          rcases own with hg | ho
          · simp [callee, hl, hg]
          · exact (own_name h hf hn ho _).1
        rw [hi]
        by_cases hlive : n ∈ f.live new
        · simp only [step, hc, hl, hlive, ite_true]
          rcases own with hg | ho
          · simp [callee, lookup_eq h hf hlive, hg]
          · exact (own_name h hf hlive (Nat.le_trans ho hon) _).1
        · have : ∃ m ∈ f.names, n.first < m.first ∧ m.first ≤ new := by
            refine Classical.byContradiction fun hne =>
              hlive (StdFn.mem_live.mpr ⟨hn', fun m hm hnm => ?_⟩)
            exact Nat.not_le.mp fun hle => hne ⟨m, hm, hnm, hle⟩
          obtain ⟨m, hm, -, hme⟩ := this
          obtain ⟨k, hk, hke, hx⟩ := nameIn_live hm hme
          simp only [step, hc, hl, hlive, ite_false, hx]
          exact (own_name h hf hk hke _).1

/-- And no use stops `migrate` in vain: left as it is, one that does would name something else. -/
theorem refused_differs {std : List StdFn} {gives : String → String → Option String}
    {old new : Nat} {u : Use} (hr : refused std gives old new u = true) :
    step std gives old new u = u ∧ u.names std gives new ≠ u.names std gives old := by
  cases u with
  | qualified t m => cases hr
  | plain type x q =>
    simp only [refused] at hr
    split at hr
    · next t m hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hr
      exact ⟨by simp [step, hc, hr.1], by simpa [Use.names, hc] using hr.2⟩
    · cases hr

/-- `stilt migrate` on a use: each edition after the package's, in order (editions.migrate). -/
def migrate (std : List StdFn) (gives : String → String → Option String) :
    Nat → List Nat → Use → Use
  | _, [], u => u
  | old, new :: rest, u => migrate std gives new rest (step std gives old new u)

/-- Whether the use stops `migrate`, at one of the editions. -/
def refuses (std : List StdFn) (gives : String → String → Option String) :
    Nat → List Nat → Use → Bool
  | _, [], _ => false
  | old, new :: rest, u =>
    refused std gives old new u || refuses std gives new rest (step std gives old new u)

/-- A migration keeps what a program means: in the newest edition, what `migrate` wrote for a use
names what the use named in the package's own edition, whether that is an item of `std` or a method
of a trait, whatever the editions between rename, and whatever traits are in scope. The package has
no error before, so each use names something, and with a use that it can't keep, `migrate` writes
nothing (editions.migrate).

Missing from editions.migrate: the checks before and after, the manifest's edition, what the report
says, and the names that a macro's template or quote writes. -/
theorem migrate_keeps {std : List StdFn} (h : Apart std)
    {gives : String → String → Option String} {old : Nat} {news : List Nat} {u : Use}
    (hs : (old :: news).Pairwise (· ≤ ·)) (hu : u.names std gives old ≠ .none)
    (hr : refuses std gives old news u = false) :
    (migrate std gives old news u).names std gives (news.getLastD old) =
      u.names std gives old := by
  induction news generalizing old u with
  | nil => rfl
  | cons new rest ih =>
    simp only [refuses, Bool.or_eq_false_iff] at hr
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have hk := step_keeps h (h1 new List.mem_cons_self) hu hr.1
    rw [List.getLastD_cons, migrate, ih h2 (hk ▸ hu) hr.2, hk]

/-! ## Edition 2028 -/

/-- Items whose types and names, all together, hold nothing twice are apart. -/
theorem apart_of_nodup {std : List StdFn}
    (h : (std.flatMap fun f => f.names.map fun n => (f.type, n.text)).Nodup) : Apart std := by
  obtain ⟨own, two⟩ := List.pairwise_flatMap.mp h
  have one : ∀ f ∈ std, ∀ n ∈ f.names, ∀ m ∈ f.names, n.text = m.text → n = m := by
    intro f hf n hn m hm he
    have hp := List.pairwise_map.mp (own f hf)
    refine Classical.byContradiction fun hne => ?_
    rcases pairwise_mem hp hn hm hne with h | h
    · exact h (by rw [he])
    · exact h (by rw [he])
  intro f hf g hg ht n hn m hm he
  have hfg : f = g := Classical.byContradiction fun hne => by
    rcases pairwise_mem two hf hg hne with h | h
    · exact h _ (List.mem_map.mpr ⟨n, hn, rfl⟩) _ (List.mem_map.mpr ⟨m, hm, rfl⟩) (by rw [ht, he])
    · exact h _ (List.mem_map.mpr ⟨m, hm, rfl⟩) _ (List.mem_map.mpr ⟨n, hn, rfl⟩) (by rw [ht, he])
  subst hfg
  exact ⟨rfl, one f hf n hn m hm he⟩
where
  pairwise_mem {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b : α}
      (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
    induction h with
    | nil => cases ha
    | cons hr _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact .inl (hr _ hb')
      · exact .inr (hr _ ha')
      · exact ih ha' hb'

/-- The methods of a type that no edition renames, by their names. -/
def kept (type : String) (names : List String) : List StdFn :=
  names.map fun x => ⟨type, ⟨x, 2027⟩, []⟩

/-- A method that edition 2028 renames. -/
def renamed (type old new : String) : StdFn := ⟨type, ⟨old, 2027⟩, [⟨new, 2028⟩]⟩

/-- The items of the five types with methods that edition 2028 renames (editions.renames), and
`List.pop_at`, whose first edition it is (editions.added-methods). -/
def std2028 : List StdFn := [
  renamed "Map" "extend" "merge",
  renamed "str" "find" "index_of",
  renamed "str" "rfind" "last_index_of",
  renamed "str" "count" "count_of",
  renamed "List" "remove" "remove_at",
  renamed "net.Stream" "set_timeout" "set_timeout_ms",
  renamed "net.Socket" "set_timeout" "set_timeout_ms",
  ⟨"List", ⟨"pop_at", 2028⟩, []⟩] ++
  kept "str" [
    "len", "is_empty", "contains", "starts_with", "ends_with", "slice", "split", "lines",
    "trim", "replace", "chars", "bytes", "ascii_upper", "ascii_lower", "join", "trim_start",
    "trim_end", "strip_prefix", "strip_suffix", "split_once", "rsplit_once", "replace_first",
    "repeat", "split_whitespace", "pad_start", "pad_end", "char_count", "reversed", "is_ascii",
    "is_ascii_digit", "is_ascii_alpha", "is_ascii_alphanumeric", "is_ascii_whitespace",
    "is_ascii_upper", "is_ascii_lower", "eq_ignore_ascii_case", "code_points",
    "from_code_point", "from_code_points", "from_utf8", "from_utf8_lossy", "to_i8", "to_i16",
    "to_i32", "to_i64", "to_u8", "to_u16", "to_u32", "to_u64", "to_f32", "to_f64", "with_c_str"] ++
  kept "List" [
    "new", "len", "is_empty", "get", "push", "pop", "insert", "slice", "sorted_by",
    "sorted_desc_by", "sort_by", "sort_desc_by", "map", "filter", "filter_map", "fold", "any",
    "all", "find", "first", "last", "reversed", "reverse", "concat", "zip", "enumerate", "skip",
    "take", "retain", "repeat", "generate", "flatten", "unzip", "find_index", "count",
    "flat_map", "scan", "reduce", "partition", "group_by", "count_by", "chunks", "windows",
    "take_while", "skip_while", "split_at", "take_last", "skip_last", "min_by", "max_by",
    "sorted_with", "sort_with", "partition_point", "swap", "extend", "with_ptr", "with_mut_ptr",
    "clear", "truncate", "contains", "index_of", "deduped", "dedup", "starts_with", "ends_with",
    "distinct", "sorted", "sorted_desc", "sort", "sort_desc", "min", "max", "is_sorted",
    "binary_search"] ++
  kept "Map" [
    "new", "with_default", "len", "is_empty", "contains", "get", "insert", "remove", "entries",
    "keys", "values", "from_entries", "get_or", "get_or_insert", "retain", "filter",
    "map_values", "merged", "clear"] ++
  kept "net.Socket" [
    "port", "send_to", "receive", "close"] ++
  kept "net.Stream" [
    "write", "write_bytes", "read_line", "read_bytes", "read_all", "close_write", "close"]

/-- Edition 2028 gives no method a name that another of its type has or had. -/
theorem std2028_apart : Apart std2028 := apart_of_nodup (by decide +kernel)

/-- `"banana".find("an")` names nothing in edition 2028, and `index_of` the same method in both
editions. `List.find` has another type, and keeps its name (editions.renames). -/
example :
    callee std2028 2027 none "str" "find" = .inherent "str" "find" ∧
      callee std2028 2028 none "str" "find" = .none ∧
      callee std2028 2027 none "str" "index_of" = .inherent "str" "find" ∧
      callee std2028 2028 none "str" "index_of" = .inherent "str" "find" ∧
      callee std2028 2028 none "List" "find" = .inherent "List" "find" := by
  decide +kernel

/-- A dependency's trait that gives strings an `index_of`, in scope in the package. -/
def indexed : String → String → Option String
  | "str", "index_of" => some "Indexed"
  | _, _ => none

/-- In edition 2027, `s.index_of(x)` names the trait's method, and edition 2028 would give the call
to `str`. So `migrate` writes `Indexed.index_of(s, x)`, and `s.index_of(x)` for `s.find(x)`, which
no trait takes. -/
example :
    (Use.plain "str" "index_of" true).names std2028 indexed 2027 = .trait "Indexed" "index_of" ∧
      (Use.plain "str" "index_of" true).names std2028 indexed 2028 = .inherent "str" "find" ∧
      migrate std2028 indexed 2027 [2028] (.plain "str" "index_of" true) =
        .qualified "Indexed" "index_of" ∧
      migrate std2028 indexed 2027 [2028] (.plain "str" "find" true) =
        .plain "str" "index_of" true := by
  decide +kernel

/-- When a macro writes the call, it has no qualified form as it stands, so it stops `migrate`. -/
example : refuses std2028 indexed 2027 [2028] (.plain "str" "index_of" false) = true := by
  decide +kernel

/-- A `std` of which two editions rename one method. -/
def twice : List StdFn := [⟨"List", ⟨"contains", 2027⟩, [⟨"includes", 2028⟩, ⟨"has", 2029⟩]⟩]

/-- A package of the first edition goes through both, and one of edition 2028 through the second.
The name of 2028 names nothing in 2029. -/
example :
    migrate twice (fun _ _ => none) 2027 [2028, 2029] (.plain "List" "contains" true) =
        .plain "List" "has" true ∧
      migrate twice (fun _ _ => none) 2028 [2029] (.plain "List" "includes" true) =
        .plain "List" "has" true ∧
      callee twice 2027 none "List" "includes" = .inherent "List" "contains" ∧
      callee twice 2029 none "List" "includes" = .none := by
  decide

/-- An edition can't give a method a name that the type has. Nor can it swap two names, or give one
that an edition took from another method: in edition 2027 each would name two methods. -/
example :
    ¬Apart [renamed "List" "contains" "len", ⟨"List", ⟨"len", 2027⟩, []⟩] ∧
      ¬Apart [renamed "List" "contains" "len", renamed "List" "len" "contains"] ∧
      ¬Apart [renamed "str" "find" "index_of", ⟨"str", ⟨"search", 2027⟩, [⟨"find", 2029⟩]⟩] := by
  simp [Apart, OneIn, renamed, StdFn.names]

end Stilt.Names.Editions
