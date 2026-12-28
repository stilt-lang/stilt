/-!
# The names of modules

A module's name is the path of its file below the module root (program.module-names),
and a package names the modules of its dependencies after the dependencies
(packages.modules-of-dependencies). This file proves that these names have one home each:
two files of a package never give one name, written as text or as segments, and in a
package's view no module of its own, of `std` or of a dependency shares a name with
another. Both need the rules on the segments, as the counterexamples at the end show.

The model starts from the paths of a program's files. How they are found on a disk, through
symbolic links and past entries that start with `.`, is outside it.
-/

namespace Stilt.Names

/-- A module's name: the segments of its file's path below the module root, without the
`.lt`, as `["a", "b"]` for `a/b.lt`. -/
abbrev ModName := List String

/-! ## Names as text -/

/-- A module's name as code writes it, its segments joined by `.`. -/
def dotted : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: t :: rest => s ++ '.' :: dotted (t :: rest)

/-- Texts without a `.` before the first one are determined by the whole. -/
theorem split_dot {s t r r' : List Char} (hs : '.' ∉ s) (ht : '.' ∉ t)
    (h : s ++ '.' :: r = t ++ '.' :: r') : s = t ∧ r = r' := by
  induction s generalizing t with
  | nil =>
      cases t with
      | nil => simpa using h
      | cons c t => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) ht
  | cons c s ih =>
      cases t with
      | nil => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hs
      | cons d t =>
          simp only [List.cons_append, List.cons.injEq] at h
          simp only [List.mem_cons, not_or] at hs ht
          have := ih hs.2 ht.2 h.2
          exact ⟨by rw [h.1, this.1], this.2⟩

/-- Two modules never have one name as text, so a path written in code names one file:
segments without a `.` can be read back from the text (program.module-names). -/
theorem dotted_injective : ∀ {a b : List (List Char)},
    (∀ s ∈ a, '.' ∉ s) → (∀ s ∈ b, '.' ∉ s) → a ≠ [] → b ≠ [] →
    dotted a = dotted b → a = b
  | [], _, _, _, ha, _, _ => absurd rfl ha
  | _, [], _, _, _, hb, _ => absurd rfl hb
  | [s], [t], _, _, _, _, h => by simpa [dotted] using h
  | [s], t :: u :: rest, ha, _, _, _, h => by
      simp only [dotted] at h
      exact absurd (by rw [h]; simp) (ha s (by simp))
  | s :: u :: rest, [t], _, hb, _, _, h => by
      simp only [dotted] at h
      exact absurd (by rw [← h]; simp) (hb t (by simp))
  | s :: u :: rest, t :: v :: rest', ha, hb, _, _, h => by
      simp only [dotted] at h
      have hst := split_dot (ha s (by simp)) (hb t (by simp)) h
      have := dotted_injective (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by simp) (by simp) hst.2
      rw [hst.1, this]

/-! ## Valid names -/

/-- The words that can't be names. -/
def reserved : List String :=
  ["const", "fn", "impl", "module", "pub", "test", "trait", "type", "use",
   "inout", "let", "var", "break", "continue", "else", "for", "if", "in", "loop", "match",
   "return", "while", "assert", "catch", "raise", "try", "false", "self", "Self", "true",
   "async", "await", "comptime", "effect", "extern", "handler", "macro", "quote", "resume",
   "syntax", "unsafe", "when", "where", "with", "yield"]

/-- The primitive types' names. -/
def primitives : List String :=
  ["bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "str"]

/-- A character of an identifier. -/
def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- A segment of a module's name: a lowercase identifier, by its first letter, that is
neither a reserved word nor a primitive type's name (program.module-names). -/
def segmentOk (s : String) : Bool :=
  s.toList.all identChar && !(s.toList.head?.any Char.isDigit)
    && (s.toList.find? Char.isAlpha).any Char.isLower
    && !reserved.contains s && !primitives.contains s

/-- A segment that program.module-names accepts holds no `.`, so `dotted_injective`
applies to every valid name. -/
theorem segmentOk_no_dot {s : String} (h : segmentOk s = true) : '.' ∉ s.toList := by
  intro hd
  simp only [segmentOk, Bool.and_eq_true, List.all_eq_true] at h
  exact absurd (h.1.1.1.1 '.' hd) (by decide)

/-- Whether a package whose dependencies are `deps` can have a module of this name: each
segment is valid, and the first is neither `std` nor a dependency's name. Otherwise the
file is E0200 (program.module-names, packages.imports). -/
def ownOk (deps : List String) (m : ModName) : Bool :=
  !m.isEmpty && m.all segmentOk && !(("std" :: deps).contains (m.headD ""))

/-- A name that a package can give itself, which is its key in the manifests that depend on
it: a valid first segment of a module's name, other than `main`. -/
def packageNameOk (name : String) : Bool := ownOk [] [name] && name != "main"

/-! ## A package's view -/

/-- Where a module that a package can name comes from: the package itself, the standard
library, or a dependency that its manifest names. -/
inductive Origin where
  | own
  | std
  | dep (name : String)
  deriving DecidableEq, Repr

/-- The name by which a package names the module `m` of `o`: its own by their names, those
of `std` after `std`, the module `main` of a dependency `D` as `D`, and the module `a.b` of
`D` as `D.a.b` (packages.modules-of-dependencies). -/
def nameIn : Origin → ModName → ModName
  | .own, m => m
  | .std, m => "std" :: m
  | .dep d, m => if m = ["main"] then [d] else d :: m

/-- A module that the package of the dependencies `deps` can name: a valid one of its own,
one of `std`, or one of a dependency (packages.imports).

Missing from packages.imports: E0218, for a module of a package that isn't a dependency. -/
def Nameable (deps : List String) : Origin → ModName → Prop
  | .own, m => ownOk deps m = true
  | .std, m => m ≠ []
  | .dep d, m => d ∈ deps ∧ m ≠ []

/-- The first segment of the name of a dependency's module is the dependency's. -/
theorem head_nameIn_dep (d : String) (m : ModName) : (nameIn (.dep d) m).head? = some d := by
  simp only [nameIn]; split <;> rfl

/-- An own module's first segment is neither `std` nor a dependency's name. -/
theorem ownOk_head {deps : List String} {m : ModName} (h : ownOk deps m = true) (x : String)
    (hx : m.head? = some x) : x ≠ "std" ∧ x ∉ deps := by
  cases m with
  | nil => simp at hx
  | cons a m =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      simp only [ownOk, Bool.and_eq_true] at h
      simpa [not_or] using h.2

/-- Every module has one name in a package's view, and every name one module: two modules
that the package can name, its own, those of `std` or of its dependencies, never share a
name (packages.modules-of-dependencies, program.module-names). It needs the rule on
packages' names, by which no dependency is named `std` (packages.package-table).

Missing from program.module-names: how the files of a program are found, and what E0200 does
to the file and to the paths that name it.

Missing from packages.package-table: the keys `edition` and `link`, E0600, and when a
package needs a name. -/
theorem view_injective {deps : List String} (hdeps : ∀ d ∈ deps, packageNameOk d = true)
    {o o' : Origin} {m m' : ModName} (h : Nameable deps o m) (h' : Nameable deps o' m')
    (he : nameIn o m = nameIn o' m') : o = o' ∧ m = m' := by
  have hstd : "std" ∉ deps := fun hd => absurd (hdeps _ hd) (by decide)
  have hh := congrArg List.head? he
  cases o <;> cases o' <;> simp only [Nameable] at h h'
  case own.own => exact ⟨rfl, he⟩
  case own.std => exact absurd rfl (ownOk_head h "std" (by simpa [nameIn] using hh)).1
  case own.dep d =>
    rw [head_nameIn_dep] at hh
    exact absurd h'.1 (ownOk_head h d (by simpa [nameIn] using hh)).2
  case std.own => exact absurd rfl (ownOk_head h' "std" (by simpa [nameIn] using hh.symm)).1
  case std.std => exact ⟨rfl, by simpa [nameIn] using he⟩
  case std.dep d =>
    rw [head_nameIn_dep] at hh
    simp only [nameIn, List.head?_cons, Option.some.injEq] at hh
    exact absurd (hh ▸ h'.1) hstd
  case dep.own d =>
    rw [head_nameIn_dep] at hh
    exact absurd h.1 (ownOk_head h' d (by simpa [nameIn] using hh.symm)).2
  case dep.std d =>
    rw [head_nameIn_dep] at hh
    simp only [nameIn, List.head?_cons, Option.some.injEq] at hh
    exact absurd (hh ▸ h.1) hstd
  case dep.dep d d' =>
    rw [head_nameIn_dep, head_nameIn_dep, Option.some.injEq] at hh
    subst hh
    refine ⟨rfl, ?_⟩
    simp only [nameIn] at he
    split at he <;> split at he
    · next h1 h2 => rw [h1, h2]
    · simp only [List.cons.injEq, true_and] at he; exact absurd he.symm h'.2
    · simp only [List.cons.injEq, true_and] at he; exact absurd he h.2
    · simpa using he

/-! ## Examples -/

example : ownOk ["json"] ["orders", "parse"] = true := by decide
example : ownOk [] ["main"] = true := by decide
example : ["json", "std", "main", "Json"].map packageNameOk = [true, false, false, false] := by
  decide
/-- `Util.lt`, `my-module.lt`, `type.lt`, `a.b.lt` and `f64.lt` are invalid. -/
example : ["Util", "my-module", "type", "a.b", "f64", "_1"].map segmentOk =
    [false, false, false, false, false, false] := by decide
/-- `src/std/a.lt` is invalid in every package, and `src/json.lt` in one that depends on
`json`. -/
example : ownOk [] ["std", "a"] = false ∧ ownOk ["json"] ["json"] = false
    ∧ ownOk [] ["json"] = true := by decide

/-- Without the rule on segments, the files `a.b.lt` and `a/b.lt` have one name as text. -/
example : dotted ["a.b".toList] = dotted ["a".toList, "b".toList] := by decide

/-- Without the rule on the first segment, `src/json/decode.lt` and the module `decode` of
the dependency `json` have one name. -/
example : nameIn .own ["json", "decode"] = nameIn (.dep "json") ["decode"] := by decide

/-- Inside `json`, its modules keep their names, and its module `main.a` isn't mistaken for
the module `a` from outside. -/
example : nameIn (.dep "json") ["main"] = ["json"]
    ∧ nameIn (.dep "json") ["main", "a"] = ["json", "main", "a"]
    ∧ nameIn (.dep "json") ["a"] = ["json", "a"] := by decide

end Stilt.Names
