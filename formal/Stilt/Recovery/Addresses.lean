/-!
# Paths of declarations

A path is a list of segments: the module's name, then what edits.paths puts after it for each kind
of declaration. `module_of_path` proves that a path leaves its module in no doubt
(edits.reading-paths). `two_parts` proves which declarations of a module may share a path when the
rules on names hold (edits.one-part-per-path). `traits_of_one_name` is an example of the second
exception that the paragraph lists: two impls for one type of two traits that have one name and
come from different modules.
-/

namespace Stilt.Recovery.Edits

/-- A segment of a path: a name, or a test's name as a string literal. -/
inductive Seg where
  | name (s : String)
  | test (s : String)
  deriving DecidableEq

/-- The primitive types' names, which are lowercase and name nothing else. -/
def primitives : List String :=
  ["bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "str"]

/-- A type's or a trait's name in a path: uppercase, or a primitive type's. -/
def typeName (s : String) : Bool := (s.toList.head?.any Char.isUpper) || primitives.contains s

/-- A type constructor or a trait: its home module and its name there. -/
structure Ref where
  home : List String
  name : String
  deriving DecidableEq

inductive Kind where
  | fn | macro | const | type | trait | effect
  deriving DecidableEq

/-- The namespace of a module that an item is in (declarations.namespaces). -/
def Kind.isType : Kind → Bool
  | .type | .trait | .effect => true
  | .fn | .macro | .const => false

/-- Whether an item's name is uppercase: a function's and a macro's are lowercase. -/
def Kind.isUpper : Kind → Bool
  | .fn | .macro => false
  | .const | .type | .trait | .effect => true

/-- A declaration of a module that has an address (edits.parts). The other parts are the bodies of
these, which `Address.body` of `Stilt.Recovery.AddressText` names. -/
inductive Decl where
  /-- A function, a macro, a type, a trait, an effect or a constant at module level. -/
  | item (k : Kind) (n : String)
  | test (n : String)
  /-- A function or a constant of an inherent impl of a type, which its home module alone may
  hold. -/
  | inherent (type member : String)
  /-- A method that a trait declares. -/
  | traitMember (trait member : String)
  /-- A method of the impl of a trait for a type constructor. -/
  | implMember (trait type : Ref) (member : String)
  deriving DecidableEq

/-- What a declaration's path has after its module's name (edits.paths).

`Seg.text` of `Stilt.Recovery.AddressText` writes each segment. -/
def Decl.path : Decl → List Seg
  | .item _ n => [.name n]
  | .test n => [.test n]
  | .inherent T m => [.name T, .name m]
  | .traitMember Tr m => [.name Tr, .name m]
  | .implMember Tr T m => [.name T.name, .name Tr.name, .name m]

/-- The case of each name (`Kind.isUpper`). A type that an impl writes may be primitive. -/
def Decl.WellNamed : Decl → Prop
  | .item k n => typeName n = k.isUpper
  | .test _ => True
  | .inherent T _ => typeName T = true
  | .traitMember Tr _ => typeName Tr = true
  | .implMember _ T _ => typeName T.name = true

/-! ## The module of a path -/

/-- The path of a declaration of the module `M`. -/
def Decl.fullPath (M : List String) (d : Decl) : List Seg := M.map .name ++ d.path

/-- The module that a path names: its segments up to a type's or a trait's name, or up to the
last. -/
def moduleOf : List Seg → List String
  | .name s :: p :: ps => if typeName s then [] else s :: moduleOf (p :: ps)
  | _ => []

/-- **A path's module is never in doubt** (edits.reading-paths), since the segments of a module's
name are lowercase and never a primitive type's name. -/
theorem module_of_path {d : Decl} (hd : d.WellNamed) : ∀ {M : List String},
    (∀ s ∈ M, typeName s = false) → moduleOf (d.fullPath M) = M
  | [], _ => by
    cases d with
    | item | test => rfl
    | inherent | traitMember | implMember =>
      simp only [Decl.WellNamed] at hd
      simp [Decl.fullPath, Decl.path, moduleOf, hd]
  | s :: M, h => by
    have ih := module_of_path hd (M := M) fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hs := h s List.mem_cons_self
    have hne : d.fullPath M ≠ [] := by cases d <;> simp [Decl.fullPath, Decl.path]
    cases hp : d.fullPath M with
    | nil => exact absurd hp hne
    | cons p ps =>
      have : d.fullPath (s :: M) = .name s :: p :: ps := by
        rw [← hp]; rfl
      rw [this]
      simp only [moduleOf, hs, Bool.false_eq_true, ite_false]
      rw [← hp, ih]

/-- Declarations of two modules never share a path. -/
theorem other_module {d d' : Decl} (hd : d.WellNamed) (hd' : d'.WellNamed) {M M' : List String}
    (hM : ∀ s ∈ M, typeName s = false) (hM' : ∀ s ∈ M', typeName s = false)
    (h : d.fullPath M = d'.fullPath M') : M = M' ∧ d.path = d'.path := by
  have h1 := module_of_path hd hM
  rw [h, module_of_path hd' hM'] at h1
  subst h1
  exact ⟨rfl, List.append_cancel_left h⟩

/-! ## The declarations of a path -/

/-- **Two declarations that break a rule on names**: items of one namespace
(declarations.unique-names), tests, members of a type (traits.inherent-names) or of a trait, or
methods of two impls of one trait for one type constructor (traits.coherence). -/
def Clash : Decl → Decl → Prop
  | .item k n, .item k' n' => k.isType = k'.isType ∧ n = n'
  | .implMember Tr T m, .implMember Tr' T' m' => Tr = Tr' ∧ T = T' ∧ m = m'
  | a, b => a = b

/-- A module without an error on its names. -/
structure Named (ds : List Decl) : Prop where
  wellNamed : ∀ d ∈ ds, d.WellNamed
  unique : ds.Pairwise fun a b => ¬Clash a b
  /-- An inherent impl is in its type's module (traits.impl-blocks), and a trait's methods are in
  the trait. -/
  types : ∀ T m, .inherent T m ∈ ds → .item .type T ∈ ds
  traits : ∀ T m, .traitMember T m ∈ ds → .item .trait T ∈ ds

/-- **The declarations that may share a path.** -/
inductive Shares : Decl → Decl → Prop
  /-- A type, a trait or an effect, and a constant of its name, in the other namespace. -/
  | namespaces {k k' n} : k.isType = !k'.isType → k.isUpper → k'.isUpper →
      Shares (.item k n) (.item k' n)
  /-- Two impls of one trait, for two type constructors of one name. -/
  | types {Tr T T' m} : T ≠ T' → T.name = T'.name →
      Shares (.implMember Tr T m) (.implMember Tr T' m)
  /-- Impls of two traits of one name. -/
  | traits {Tr Tr' T T' m} : Tr ≠ Tr' → Tr.name = Tr'.name → T.name = T'.name →
      Shares (.implMember Tr T m) (.implMember Tr' T' m)

theorem pairwise_mem {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | c :: l, h, a, b, ha, hb, hab => by
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact h1 b hb'
      · exact hs _ _ (h1 a ha')
      · exact pairwise_mem hs h2 ha' hb' hab

theorem Clash.symm {a b : Decl} (h : Clash a b) : Clash b a := by
  cases a <;> cases b <;> simp_all [Clash]

/-- A type and a trait of one name are in one namespace. -/
theorem Named.type_ne_trait {ds : List Decl} (h : Named ds) {n : String}
    (h1 : .item .type n ∈ ds) (h2 : .item .trait n ∈ ds) : False :=
  pairwise_mem (fun _ _ h h' => h h'.symm) h.unique h1 h2 (by simp) ⟨rfl, rfl⟩

/-- **A path names at most one declaration of a module, with these exceptions**
(edits.one-part-per-path). -/
theorem two_parts {ds : List Decl} (h : Named ds) {a b : Decl} (hab : [a, b].Sublist ds)
    (hp : a.path = b.path) : Shares a b := by
  have hc : ¬Clash a b := by
    have := h.unique.sublist hab
    simpa using this
  have ha : a ∈ ds := hab.subset List.mem_cons_self
  have hb : b ∈ ds := hab.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have wa := h.wellNamed a ha
  have wb := h.wellNamed b hb
  cases a with
  | item k n =>
    cases b <;> simp only [Decl.path, List.cons.injEq, Seg.name.injEq, reduceCtorEq, and_true,
      and_false] at hp
    case item k' n' =>
      subst hp
      simp only [Clash, and_true] at hc
      simp only [Decl.WellNamed] at wa wb
      cases k <;> cases k' <;> simp_all [Kind.isType, Kind.isUpper] <;>
        exact .namespaces rfl rfl rfl
  | test n =>
    cases b <;> simp only [Decl.path, List.cons.injEq, reduceCtorEq, and_true, false_and,
      Seg.test.injEq] at hp
    case test => subst hp; exact absurd rfl hc
  | inherent T m =>
    cases b <;> simp only [Decl.path, List.cons.injEq, Seg.name.injEq, reduceCtorEq, and_true,
      and_false, List.cons_ne_nil] at hp
    case inherent => obtain ⟨rfl, rfl⟩ := hp; exact absurd rfl hc
    case traitMember =>
      obtain ⟨rfl, rfl⟩ := hp
      exact (h.type_ne_trait (h.types _ _ ha) (h.traits _ _ hb)).elim
  | traitMember T m =>
    cases b <;> simp only [Decl.path, List.cons.injEq, Seg.name.injEq, reduceCtorEq, and_true,
      and_false, List.cons_ne_nil] at hp
    case traitMember => obtain ⟨rfl, rfl⟩ := hp; exact absurd rfl hc
    case inherent =>
      obtain ⟨rfl, rfl⟩ := hp
      exact (h.type_ne_trait (h.types _ _ hb) (h.traits _ _ ha)).elim
  | implMember Tr T m =>
    cases b <;> simp only [Decl.path, List.cons.injEq, Seg.name.injEq, reduceCtorEq, and_true,
      and_false, List.cons_ne_nil] at hp
    case implMember Tr' T' m' =>
      obtain ⟨h1, h2, rfl⟩ := hp
      by_cases ht : Tr = Tr'
      · subst ht
        exact .types (fun hT => hc ⟨rfl, hT, rfl⟩) h1
      · exact .traits ht h2 h1

/-! ## Examples -/

/-- A module of the program that edits.paths describes. -/
example : (Decl.inherent "Point" "norm").fullPath ["main"] =
    [.name "main", .name "Point", .name "norm"] ∧
    moduleOf [.name "a", .name "b", .name "i64", .name "Show", .name "show"] = ["a", "b"] := by
  decide

/-- **Impls of two traits of one name for one type** share a path in a module without an error on
its names (edits.one-part-per-path):

```stilt
use a
use b

type Shape = { side: i64 }

impl a.Area for Shape { fn area(self) -> i64 { self.side } }
impl b.Area for Shape { fn area(self) -> i64 { 0 } }
``` -/
theorem traits_of_one_name :
    let shape : Ref := ⟨["main"], "Shape"⟩
    let ds := [.item .type "Shape", .implMember ⟨["a"], "Area"⟩ shape "area",
      .implMember ⟨["b"], "Area"⟩ shape "area"]
    Named ds ∧ (ds.map Decl.path)[1]? = (ds.map Decl.path)[2]? := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp only [Decl.WellNamed] <;> decide
  · simp [Clash]
  · intro T m h; simp at h
  · intro T m h; simp at h

end Stilt.Recovery.Edits
