import Stilt.Names.Modules

/-!
# What a path names

The names that a module sees, and what a path written in it names: its own items and the
prelude's unqualified, and every other item through a module that `use` binds
(program.qualified-names). The Reference gives each check on names as an error of its own:
a name defined twice, two imports of one name, an import named after an item, an item named
after a prelude item, a local named after an import. `Module.Ok` is those checks, and this
file proves what they buy together:

- a name that a module binds has one meaning, whatever order the scopes are searched in
  (`binds_unique`, `top_iff`);
- a prelude name means the prelude's item in every module (`prelude_fixed`);
- the path that names an item is the end of the item's one address, so a reader finds its
  home by its text (`resolve_address`), and one written bare is the module's own or the
  prelude's (`qualified`, in `Stilt.Names.Uses`);
- no local captures an import (`import_not_captured`, in `Stilt.Names.Uses`).

What an item holds is a parameter `α`. The model stops at the item: `rest`, what a path has
after it, is looked up among the item's members by type checking. It leaves out patterns,
which name a variant through the type they match (patterns.variants-by-type).
-/

namespace Stilt.Names

variable {α : Type}

/-- The two namespaces of a module (declarations.namespaces). -/
inductive Space where
  | type
  | value
  deriving DecidableEq, Repr

/-- The kinds of items. -/
inductive Kind where
  | type | trait | effect | variant | fn | const | macro
  deriving DecidableEq, Repr

/-- The namespace that holds an item of each kind (declarations.namespaces). -/
def Kind.space : Kind → Space
  | .type | .trait | .effect => .type
  | .variant | .fn | .const | .macro => .value

/-- Whether a path may go on past an item of this kind, to a member: a type's or a trait's,
an operation of an effect, or a field or method of a variant's or a constant's value. A
path through a function or a macro is E0212 (program.child-modules). -/
def Kind.hasMembers : Kind → Bool
  | .fn | .macro => false
  | _ => true

/-- An item of a module. A variant has its type's visibility (program.visibility). -/
structure Item (α : Type) where
  name : String
  kind : Kind
  isPub : Bool
  decl : α
  deriving DecidableEq, Repr

/-- The namespace that an item is in. -/
def Item.space (i : Item α) : Space := i.kind.space

/-- A module: its name, its items in the order of its file, and the paths that its `use`
declarations name. -/
structure Module (α : Type) where
  name : ModName
  items : List (Item α)
  uses : List ModName
  deriving Repr

/-- The modules that a package can name, its own among them, each by its name in the
package's view (`nameIn`). -/
abbrev Modules (α : Type) := List (Module α)

/-- The items that the module `n` declares, none when no module is named `n`. -/
def Modules.items (P : Modules α) (n : ModName) : List (Item α) :=
  match P.find? (·.name == n) with
  | some m => m.items
  | none => []

/-- Whether `n` is a namespace: a module's name or a prefix of one (program.namespaces). -/
def Modules.isNamespace (P : Modules α) (n : ModName) : Bool :=
  P.any (fun m => n.isPrefixOf m.name)

/-- The module that holds the prelude's items (program.contents). -/
def prelude : ModName := ["std", "prelude"]

/-- The item of a name in a namespace, the earlier one where two have it
(errors.several-places).

Missing from errors.several-places: where the error is, and the order of files. -/
def named (is : List (Item α)) (s : Space) (x : String) : Option (Item α) :=
  is.find? (fun i => i.name == x && i.space == s)

/-- What a path names. -/
inductive Meaning (α : Type) where
  /-- A namespace. -/
  | ns (n : ModName)
  /-- The item `i` of the module `home`, or what `rest` names among its members. -/
  | item (home : ModName) (i : Item α) (rest : List String)
  /-- A local binding, or what `rest` names in its value. -/
  | local (rest : List String)
  /-- Nothing: a name of no item (E0211). -/
  | unknown
  /-- Nothing: an item of the wrong kind (E0212). -/
  | wrongKind
  /-- Nothing: another module's private item (E0213). -/
  | hidden
  deriving DecidableEq, Repr

/-- Whether a path names something. -/
def Meaning.good : Meaning α → Bool
  | .ns _ | .item .. | .local _ => true
  | _ => false

/-! ## Paths through modules -/

/-- The item that `x` names among `is`, read as the last name of a path in the namespace
`s`, or in the type namespace and then the value namespace when a member follows
(declarations.name-lookup). -/
def pick (is : List (Item α)) (s : Space) (rest : List String) (x : String) :
    Option (Item α) :=
  if rest.isEmpty then named is s x else (named is .type x).or (named is .value x)

/-- What a path that reaches the item `i` of `home` names, written in the module `me`: the
item must be visible (program.visibility), and must have members when the path goes on. -/
def ofItem (me home : ModName) (i : Item α) (rest : List String) : Meaning α :=
  if home ≠ me ∧ i.isPub = false then .hidden
  else if rest ≠ [] ∧ i.kind.hasMembers = false then .wrongKind
  else .item home i rest

/-- What the module `me` may name of each module: its own items, and the `pub` ones of the
others (program.visibility). -/
def seen (me : ModName) (look : ModName → List (Item α)) : ModName → List (Item α) :=
  fun n => (look n).filter fun i => i.isPub || n == me

/-- What a path names from the namespace `n`, written in the module `me`, where `look` gives
the items of each module and `isNs` the namespaces: `n.x` names the item `x` of `n` when `n`
declares one that `me` may name, and otherwise the namespace `n.x` when more names follow
(program.child-modules). So a path passes over what another module keeps private, which it is
an error about only where it names nothing else (program.visibility). A path that ends at a
namespace names no item, and is one only where a `use` or the start of a longer path is read. -/
def walk (look : ModName → List (Item α)) (isNs : ModName → Bool) (me : ModName)
    (s : Space) : ModName → List String → Meaning α
  | n, [] => .ns n
  | n, x :: rest =>
      match pick (seen me look n) s rest x with
      | some i => ofItem me n i rest
      | none =>
          if rest ≠ [] ∧ isNs (n ++ [x]) = true then walk look isNs me s (n ++ [x]) rest
          else if (pick (look n) s rest x).isSome then .hidden
          else if (look n).any (·.name == x) then .wrongKind
          else if isNs (n ++ [x]) then .ns (n ++ [x])
          else .unknown

theorem ofItem_item {me home h : ModName} {i j : Item α} {rest r : List String}
    (e : ofItem me home i rest = .item h j r) : home = h ∧ i = j ∧ rest = r := by
  unfold ofItem at e
  split at e
  · simp at e
  · split at e
    · simp at e
    · simpa using e

theorem named_mem {is : List (Item α)} {s : Space} {x : String} {i : Item α}
    (h : named is s x = some i) : i ∈ is ∧ i.name = x ∧ i.space = s := by
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using this⟩

theorem pick_mem {is : List (Item α)} {s : Space} {rest : List String} {x : String}
    {i : Item α} (h : pick is s rest x = some i) : i ∈ is ∧ i.name = x := by
  unfold pick at h
  split at h
  · exact ⟨(named_mem h).1, (named_mem h).2.1⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩ <;>
      exact ⟨(named_mem h).1, (named_mem h).2.1⟩

/-- An item reached from a namespace is named by its whole address: the namespace and the
path are the item's home, its name and what follows it, so nothing along the path renames
or re-exports it (program.what-use-binds). -/
theorem walk_address {look : ModName → List (Item α)} {isNs : ModName → Bool}
    {me h : ModName} {s : Space} {i : Item α} {rest : List String} :
    ∀ {p : List String} {n : ModName}, walk look isNs me s n p = .item h i rest →
      n ++ p = h ++ i.name :: rest ∧ i ∈ look h ∧ (h ≠ me → i.isPub = true)
  | [], _, e => by simp [walk] at e
  | x :: p, n, e => by
      unfold walk at e
      split at e
      · next j hj =>
          obtain ⟨rfl, rfl, rfl⟩ := ofItem_item e
          obtain ⟨hm, hx⟩ := pick_mem hj
          simp only [seen, List.mem_filter, Bool.or_eq_true, beq_iff_eq] at hm
          exact ⟨by rw [hx], hm.1, fun hne => hm.2.resolve_right hne⟩
      · split at e
        · simpa using walk_address e
        · repeat' split at e
          all_goals cases e

/-! ## The names a module binds -/

/-- What a first name can mean: a local, an item of the module or of the prelude, or a
module that `use` binds. -/
inductive Top (α : Type) where
  | local
  | item (home : ModName) (i : Item α)
  | module (n : ModName)
  deriving DecidableEq, Repr

/-- What the module `m` binds at module level, in no order: its own items, the prelude's,
and each path of a `use` under its last name (program.what-use-binds). -/
inductive Binds (P : Modules α) (m : Module α) (s : Space) (x : String) : Top α → Prop
  | own {i} : i ∈ m.items → i.name = x → i.space = s → Binds P m s x (.item m.name i)
  | prelude {i} : i ∈ P.items prelude → i.name = x → i.space = s →
      Binds P m s x (.item prelude i)
  | use {n} : n ∈ m.uses → n.getLast? = some x → s = .value → Binds P m s x (.module n)

/-- The checks on the names of a module, each an error of the Reference:

- two items of one namespace share no name (E0208, declarations.unique-names), nor do two
  imports (program.import-clashes), nor an import and an item of the value namespace
  (program.one-value-namespace);
- outside `std.prelude`, no item and no import has the name of a prelude item in its
  namespace (E0209, program.prelude-names);
- each `use` names a namespace (E0205 and E0230, which `useError` tells apart).

Missing from declarations.unique-names: every place that declares names, but a module's
namespaces.

Missing from program.one-value-namespace: E0212, for `let m = fs` after `use std.fs`.

Missing from program.prelude-names: E0210, and the error type that the name then has. -/
structure Module.Ok (P : Modules α) (m : Module α) : Prop where
  unique : m.items.Pairwise (fun i j => ¬(i.name = j.name ∧ i.space = j.space))
  clash : m.uses.Pairwise (fun u v => u.getLast? ≠ v.getLast?)
  apart : ∀ u ∈ m.uses, ∀ i ∈ m.items, i.space = .value → u.getLast? ≠ some i.name
  items : m.name ≠ prelude → ∀ i ∈ m.items, ∀ j ∈ P.items prelude,
    ¬(i.name = j.name ∧ i.space = j.space)
  uses : ∀ u ∈ m.uses, ∀ j ∈ P.items prelude, j.space = .value → u.getLast? ≠ some j.name
  known : ∀ u ∈ m.uses, u ≠ [] ∧ P.isNamespace u = true

/-- A program whose modules have one name each, by their files, and pass the checks. -/
structure Modules.Ok (P : Modules α) : Prop where
  names : P.Pairwise (fun m m' => m.name ≠ m'.name)
  modules : ∀ m ∈ P, m.Ok P

/-- Two members of a list whose members are pairwise unrelated are one when related. -/
theorem eq_of_pairwise {β : Type} {R : β → β → Prop} (symm : ∀ a b, R a b → R b a)
    {l : List β} (h : l.Pairwise (fun a b => ¬R a b)) {a b : β} (ha : a ∈ l) (hb : b ∈ l)
    (hr : R a b) : a = b := by
  induction h with
  | nil => simp at ha
  | cons hx _ ih =>
      rcases List.mem_cons.mp ha with ea | ma <;> rcases List.mem_cons.mp hb with eb | mb
      · rw [ea, eb]
      · exact absurd (ea ▸ hr) (hx _ mb)
      · exact absurd (symm _ _ (eb ▸ hr)) (hx _ ma)
      · exact ih ma mb

/-- A module of a program with one module of each name declares what the program says. -/
theorem Modules.Ok.items_eq {P : Modules α} (h : P.Ok) {m : Module α} (hm : m ∈ P) :
    P.items m.name = m.items := by
  unfold Modules.items
  cases hf : P.find? (·.name == m.name) with
  | none => exact absurd (List.find?_eq_none.mp hf m hm) (by simp)
  | some m' =>
      have := eq_of_pairwise (R := fun a b : Module α => a.name = b.name)
        (fun _ _ e => e.symm) h.names (List.mem_of_find?_eq_some hf) hm
        (by simpa using List.find?_some hf)
      rw [this]

/-- Two items of a checked module are one when they share a name and a namespace. -/
theorem Module.Ok.one {P : Modules α} {m : Module α} (ok : m.Ok P) {i j : Item α}
    (hi : i ∈ m.items) (hj : j ∈ m.items) (hn : i.name = j.name) (hs : i.space = j.space) :
    i = j :=
  eq_of_pairwise (R := fun a b : Item α => a.name = b.name ∧ a.space = b.space)
    (fun _ _ e => ⟨e.1.symm, e.2.symm⟩) ok.unique hi hj ⟨hn, hs⟩

/-- So are two items of one module of a checked program. -/
theorem Modules.Ok.one {P : Modules α} (hP : P.Ok) {n : ModName} {i j : Item α}
    (hi : i ∈ P.items n) (hj : j ∈ P.items n) (hn : i.name = j.name)
    (hs : i.space = j.space) : i = j := by
  unfold Modules.items at hi hj
  split at hi
  · next k hk =>
      rw [hk] at hj
      exact (hP.modules k (List.mem_of_find?_eq_some hk)).one hi hj hn hs
  · simp at hi

/-- Every name that a checked module binds has one meaning in each namespace, so the order
in which the scopes are searched never matters (program.prelude-names,
program.one-value-namespace, program.import-clashes, declarations.unique-names). -/
theorem binds_unique {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P)
    {s : Space} {x : String} {t t' : Top α}
    (h : Binds P m s x t) (h' : Binds P m s x t') : t = t' := by
  have ok := hP.modules m hm
  have cross : ∀ {i j : Item α}, i ∈ m.items → j ∈ P.items prelude → i.name = j.name →
      i.space = j.space → Top.item m.name i = .item prelude j := by
    intro i j hi hj hn hs
    by_cases hp : m.name = prelude
    · rw [← hp, hP.items_eq hm] at hj
      rw [hp, ok.one hi hj hn hs]
    · exact absurd ⟨hn, hs⟩ (ok.items hp i hi j hj)
  cases h with
  | own hi hx hs =>
      cases h' with
      | own hj hx' hs' => rw [ok.one hi hj (hx.trans hx'.symm) (hs.trans hs'.symm)]
      | prelude hj hx' hs' => exact cross hi hj (hx.trans hx'.symm) (hs.trans hs'.symm)
      | use hn hl hv => exact absurd (hx ▸ hl) (ok.apart _ hn _ hi (hs.trans hv))
  | prelude hi hx hs =>
      cases h' with
      | own hj hx' hs' => exact (cross hj hi (hx'.trans hx.symm) (hs'.trans hs.symm)).symm
      | prelude hj hx' hs' => rw [hP.one hi hj (hx.trans hx'.symm) (hs.trans hs'.symm)]
      | use hn hl hv => exact absurd (hx ▸ hl) (ok.uses _ hn _ hi (hs.trans hv))
  | use hn hl hv =>
      cases h' with
      | own hj hx' hs' => exact absurd (hx' ▸ hl) (ok.apart _ hn _ hj (hs'.trans hv))
      | prelude hj hx' hs' => exact absurd (hx' ▸ hl) (ok.uses _ hn _ hj (hs'.trans hv))
      | use hn' hl' _ =>
          rw [eq_of_pairwise (R := fun u v : ModName => u.getLast? = v.getLast?)
            (fun _ _ e => e.symm) ok.clash hn hn' (hl.trans hl'.symm)]

/-! ## What a path names -/

/-- What `x` binds in the namespace `s`, searched in one order: the locals, the module's
items, the prelude's and the imports. -/
def top (P : Modules α) (m : Module α) (locals : List String) (s : Space) (x : String) :
    Option (Top α) :=
  if s = .value ∧ locals.contains x then some .local
  else match named m.items s x with
    | some i => some (.item m.name i)
    | none => match named (P.items prelude) s x with
      | some i => some (.item prelude i)
      | none => if s = .value then (m.uses.find? (·.getLast? == some x)).map .module else none

/-- The first name of a path, as `pick` reads the later ones: in the namespace `s` when it
stands alone, and in the type namespace and then the value namespace when a member follows
(declarations.name-lookup). -/
def first (P : Modules α) (m : Module α) (locals : List String) (s : Space)
    (rest : List String) (x : String) : Option (Top α) :=
  if rest.isEmpty then top P m locals s x
  else (top P m locals .type x).or (top P m locals .value x)

/-- What a path names in the module `m`, where the locals `locals` are in scope and its
last name is read in the namespace `s`. -/
def resolve (P : Modules α) (m : Module α) (locals : List String) (s : Space) :
    List String → Meaning α
  | [] => .unknown
  | x :: rest => match first P m locals s rest x with
    | some .local => .local rest
    | some (.item home i) => ofItem m.name home i rest
    | some (.module n) => walk P.items P.isNamespace m.name s n rest
    | none => .unknown

/-- What the search finds is bound. -/
theorem binds_of_top {P : Modules α} {m : Module α} {locals : List String} {s : Space}
    {x : String} {t : Top α} (h : top P m locals s x = some t) :
    t = .local ∧ x ∈ locals ∧ s = .value ∨ Binds P m s x t := by
  unfold top at h
  split at h
  · next hl =>
      simp only [Option.some.injEq] at h
      exact .inl ⟨h.symm, by simpa using hl.2, hl.1⟩
  · right
    split at h
    · next i hi =>
        obtain ⟨a, b, c⟩ := named_mem hi
        simp only [Option.some.injEq] at h
        exact h ▸ .own a b c
    · split at h
      · next i hi =>
          obtain ⟨a, b, c⟩ := named_mem hi
          simp only [Option.some.injEq] at h
          exact h ▸ .prelude a b c
      · split at h
        · next hs =>
            obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
            exact .use (List.mem_of_find?_eq_some hn) (by simpa using List.find?_some hn) hs
        · simp at h

/-- What is bound, the search finds something for. -/
theorem top_of_binds {P : Modules α} {m : Module α} {locals : List String} {s : Space}
    {x : String} {t : Top α} (h : Binds P m s x t) : ∃ t', top P m locals s x = some t' := by
  unfold top
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · next hn =>
        split
        · exact ⟨_, rfl⟩
        · next hp =>
            cases h with
            | own hi hx hs => exact absurd (List.find?_eq_none.mp hn _ hi) (by simp [hx, hs])
            | prelude hi hx hs =>
                exact absurd (List.find?_eq_none.mp hp _ hi) (by simp [hx, hs])
            | use hn hl hs =>
                cases hf : m.uses.find? (·.getLast? == some x) with
                | none => exact absurd (List.find?_eq_none.mp hf _ hn) (by simp [hl])
                | some n' => exact ⟨.module n', by simp [hs]⟩

/-- In a checked module, the search gives a name its one meaning, unless a local of the
name shadows it. -/
theorem top_iff {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P)
    {locals : List String} {s : Space} {x : String} (hx : s = .value → x ∉ locals)
    {t : Top α} : top P m locals s x = some t ↔ Binds P m s x t := by
  have only : ∀ {t}, top P m locals s x = some t → Binds P m s x t := fun h =>
    (binds_of_top h).resolve_left (fun ⟨_, hl, hs⟩ => hx hs hl)
  refine ⟨only, fun h => ?_⟩
  obtain ⟨t', ht⟩ := top_of_binds (locals := locals) h
  rw [ht, binds_unique hP hm (only ht) h]

/-- A prelude name means the prelude's item in every checked module, whatever the module
declares and imports, wherever no local has it: no other item and no import captures it
(program.prelude-names, program.contents). So does a variant's name beside a trait's of
one name, as `Eq` in a module with a variant `Eq` is still the trait where a trait is read
(program.prelude-namespaces).

Missing from program.contents: the list of the prelude's items, which is a parameter here.

Missing from program.prelude-namespaces: a name that a member follows, which takes the type
namespace first, and patterns. -/
theorem prelude_fixed {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P)
    {i : Item α} (hi : i ∈ P.items prelude) {locals : List String}
    (hl : i.space = .value → i.name ∉ locals) :
    top P m locals i.space i.name = some (.item prelude i) :=
  (top_iff hP hm hl).mpr (.prelude hi rfl rfl)

/-- The path that names an item is the end of the item's address, its module's name and its
own, with what follows it: an item has one home, which each path to it spells the end of,
since `use` renames nothing (program.what-use-binds). Another module's item is named only
when it is `pub` (program.visibility).

Missing from program.visibility: members of `impl` blocks, and methods of trait impls. And a
name that a macro's template writes, which sees what the macro's module keeps private
(macros.hygiene). -/
theorem resolve_address {P : Modules α} {m : Module α} (hP : P.Ok) (hm : m ∈ P)
    {locals : List String} {s : Space} {p : List String} {home : ModName} {i : Item α}
    {rest : List String} (h : resolve P m locals s p = .item home i rest) :
    p <:+ home ++ i.name :: rest ∧ i ∈ P.items home ∧
      (home ≠ m.name → i.isPub = true) := by
  cases p with
  | nil => simp [resolve] at h
  | cons x r =>
      have vis : ∀ {h' : ModName} {j : Item α}, ofItem m.name h' j r = .item home i rest →
          (home ≠ m.name → i.isPub = true) := by
        intro h' j e hne
        obtain ⟨rfl, rfl, rfl⟩ := ofItem_item e
        unfold ofItem at e
        cases hp : j.isPub with
        | true => rfl
        | false => simp [hne, hp] at e
      simp only [resolve] at h
      split at h
      · simp at h
      · next h' j hf =>
          have hv := vis h
          obtain ⟨rfl, rfl, rfl⟩ := ofItem_item h
          have hb : ∃ s', Binds P m s' x (.item h' j) := by
            unfold first at hf
            split at hf
            · exact ⟨_, (binds_of_top hf).resolve_left (by simp)⟩
            · rcases Option.or_eq_some_iff.mp hf with hf | ⟨_, hf⟩ <;>
                exact ⟨_, (binds_of_top hf).resolve_left (by simp)⟩
          obtain ⟨_, hb⟩ := hb
          cases hb with
          | own hi hx _ => exact ⟨⟨m.name, by rw [hx]⟩, by rw [hP.items_eq hm]; exact hi, hv⟩
          | prelude hi hx _ => exact ⟨⟨prelude, by rw [hx]⟩, hi, hv⟩
      · next n hf =>
          have hn : n.getLast? = some x := by
            have : ∃ s', Binds P m s' x (.module n) := by
              unfold first at hf
              split at hf
              · exact ⟨_, (binds_of_top hf).resolve_left (by simp)⟩
              · rcases Option.or_eq_some_iff.mp hf with hf | ⟨_, hf⟩ <;>
                  exact ⟨_, (binds_of_top hf).resolve_left (by simp)⟩
            obtain ⟨_, hb⟩ := this
            cases hb with
            | use _ hl _ => exact hl
          obtain ⟨hw, hi, hv⟩ := walk_address h
          obtain ⟨n', rfl⟩ := List.getLast?_eq_some_iff.mp hn
          exact ⟨⟨n', by rw [← hw]; simp⟩, hi, hv⟩
      · simp at h

end Stilt.Names
