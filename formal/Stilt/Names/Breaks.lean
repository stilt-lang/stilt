import Stilt.Names.History

/-!
# Versions that need no new major version and break a caller

`compatible` has conditions, and this file shows that each is needed. Each section has two
versions of a package `geo`, the change that versions.change-needed asks between them,
computed, and a caller that checked against the first and doesn't against the second, or
that checks and means something else.

versions.minor-changes-that-break lists three such changes: an added impl that makes a call
ambiguous (`ambiguous_impl`), an added inherent member that clashes with a method of a trait
that a dependent implements (`clashing_member`), and an added item that hides a child module
(`hidden_child`). An item or a member that is private, which is no part of the API
(versions.outside-api), does none of this: each theorem has the private one beside the `pub`
one, and the caller checks against it with the meaning that it had (program.visibility).

The paragraph says that a dependent that such a change breaks fails at its check, never while
it runs. Two things here are not in it and refute that sentence, and both implementations agree
with them:

- a type added beside a `pub` constant or variant of its name takes the paths that went on
  past it (`shadowed_constant`), and the dependent may check, and run something else;
- a function added to a type, or an impl of a trait in scope, takes the calls of a field of
  the same name (`shadowed_field`, `shadowed_field_impl`), and the dependent may check, and
  run something else.
-/

namespace Stilt.Names.Breaks

/-- An item that isn't a function, or is private. -/
def shape (name : String) (kind : Kind) (s : String) (isPub := true) :
    Item (Decl String) := ⟨name, kind, isPub, .shape s⟩

def privateFn (name sig : String) : Item (Decl String) := ⟨name, .fn, false, .fn sig {}⟩

/-- A caller of the package whose only code is a path. -/
def onePath (start home : ModName) (path rest : List String) (i : Item (Decl String))
    (need : Need String) : Caller String :=
  { paths := [⟨start, path, .value, home, i.name, i.kind, rest, need⟩] }

/-! ## An item that hides a child module -/

/-- `geo.flat.area` is a function of the module `geo.flat`. -/
def child (items : List (Item (Decl String))) : Package String :=
  { modules := [⟨["geo"], pubFn "len" "fn()" :: items, []⟩,
      ⟨["geo", "flat"], [pubFn "area" "fn()"], []⟩] }

def childCaller : Caller String :=
  onePath ["geo"] ["geo", "flat"] ["flat", "area"] [] (pubFn "area" "fn()") (.fn "fn()" [] false)

/-- A `pub` function `flat` in `geo` needs a new minor version and breaks a caller of
`geo.flat.area`. A private one needs nothing, and the caller's path goes on past it
(versions.minor-changes-that-break, versions.outside-api, program.child-modules). -/
theorem hidden_child :
    (child []).api.change (child [pubFn "flat" "fn()"]).api = .minor ∧
      (child []).api.change (child [privateFn "flat" "fn()"]).api = .patch ∧
      childCaller.Checks (child []) ∧ ¬childCaller.Checks (child [pubFn "flat" "fn()"]) ∧
      childCaller.Checks (child [privateFn "flat" "fn()"]) := by
  have checks (Q : Package String) (hw : walk Q.modules.items Q.modules.isNamespace outside
      .value ["geo"] ["flat", "area"] = .item ["geo", "flat"] (pubFn "area" "fn()") [])
      (hio : Q.io = false) (hun : Q.unsafeCode = false) : childCaller.Checks Q := by
    refine ⟨?_, by simp [childCaller, onePath], by simp [childCaller, onePath], by
      simp [childCaller, onePath], by simp [childCaller, onePath], by
      simp [childCaller, onePath], by simp [hio], by simp [hun]⟩
    intro u hu
    simp only [childCaller, onePath, List.mem_singleton] at hu
    subst hu
    exact ⟨pubFn "area" "fn()", hw, rfl, rfl, rfl, by
      simp [pubFn, Decl.meets, Facts.within]⟩
  refine ⟨by decide, by decide, checks _ (by decide) rfl rfl, fun h => ?_,
    checks _ (by decide) rfl rfl⟩
  · obtain ⟨i, hi, _⟩ := h.paths _ (List.mem_singleton.mpr rfl)
    exact absurd hi (by simp [show walk (child [pubFn "flat" "fn()"]).modules.items
      (child [pubFn "flat" "fn()"]).modules.isNamespace outside .value ["geo"]
      ["flat", "area"] = .wrongKind by decide])

/-! ## A type beside a constant of its name -/

/-- `geo.Origin` is a constant, a `Point`, and `geo.Origin.norm()` calls its method. -/
def constant (items : List (Item (Decl String))) : Package String :=
  geo ([shape "Point" .type "{ x: i64 }", shape "Origin" .const "Point"] ++ items)

/-- An added type `Origin` needs a new minor version, and takes the path `geo.Origin.norm`
from the constant: its member `norm` is then a function of the type. The path names an item
both times, so nothing says that the program changed. A private type needs nothing, and takes
nothing (declarations.name-lookup, versions.minor-changes-that-break, program.visibility).

Missing from versions.minor-changes-that-break: its last sentence, "a dependent that such a
change breaks fails at its check, never while it runs", which this theorem and
`shadowed_field` refute. -/
theorem shadowed_constant :
    let look (Q : Package String) := walk Q.modules.items Q.modules.isNamespace outside
      .value ["geo"] ["Origin", "norm"]
    (constant []).api.change (constant [shape "Origin" .type "{}"]).api = .minor ∧
      (constant []).api.change (constant [shape "Origin" .type "{}" false]).api = .patch ∧
      look (constant []) = .item ["geo"] (shape "Origin" .const "Point") ["norm"] ∧
      look (constant [shape "Origin" .type "{}"]) =
        .item ["geo"] (shape "Origin" .type "{}") ["norm"] ∧
      look (constant [shape "Origin" .type "{}" false]) =
        .item ["geo"] (shape "Origin" .const "Point") ["norm"] := by
  decide

/-! ## A method of the name of a field -/

/-- `geo.Job` is a record with a field `run`, which holds a function. -/
def job (members : List (Item (Decl String))) (impls : List (Impl String) := []) :
    Package String :=
  { modules := [⟨["geo"], [shape "Job" .type "{ run: fn(i64) -> i64 }",
      ⟨"Runner", .trait, true, .trait [⟨"run", "fn(self, i64) -> i64", none⟩]⟩], []⟩]
    members := members.map fun i => ⟨["geo"], "Job", i⟩
    impls := impls }

/-- The type and the trait of the examples, by their addresses. -/
def jobType : ModName × String := (["geo"], "Job")
def runner : ModName × String := (["geo"], "Runner")

def runnerImpl : Impl String := ⟨runner, jobType, "Runner for Job", [("run", {})]⟩

theorem no_gives {Q : Package String} (h : Q.impls = []) {scope : List (ModName × String)}
    {m : String} (t : ModName × String) : ¬Q.gives [] scope jobType m t := by
  rintro ⟨_, ⟨k, hk, _⟩ | h'⟩
  · simp [h] at hk
  · cases h'

/-- The type's members, where it has no `pub` function `run`. -/
theorem job_unseen {members : List (Item (Decl String))} {impls : List (Impl String)}
    (h : ∀ i ∈ (job members impls).membersOf jobType, i.name = "run" → i.isPub = false) :
    (job members impls).NoneSeen jobType "run" := fun i hi => by
  simp [h i (named_mem hi).1 (named_mem hi).2.1]

/-- A caller's `j.run(3)` calls the field. An added inherent `run` needs a new minor
version and takes the call: it checks, and runs something else. A private one needs
nothing, and leaves the call to the field (traits.method-resolution,
versions.minor-changes-that-break, program.visibility). -/
theorem shadowed_field :
    (job []).api.change (job [pubFn "run" "fn(self, i64) -> i64"]).api = .minor ∧
      (job []).api.change (job [privateFn "run" "fn(self, i64) -> i64"]).api = .patch ∧
      Calls (job []) [] [] jobType "run" ["run"] .field ∧
      Calls (job [pubFn "run" "fn(self, i64) -> i64"]) [] [] jobType "run" ["run"] .inherent ∧
      Calls (job [privateFn "run" "fn(self, i64) -> i64"]) [] [] jobType "run" ["run"]
        .field :=
  ⟨by decide, by decide, .field (job_unseen (by decide)) (no_gives rfl) (by simp),
    .inherent (i := pubFn "run" "fn(self, i64) -> i64") (by decide) rfl (by decide),
    .field (job_unseen (by decide)) (no_gives rfl) (by simp)⟩

/-- An impl of a trait that the caller has in scope takes the call too, and needs a new
minor version. -/
theorem shadowed_field_impl :
    (job []).api.change (job [] [runnerImpl]).api = .minor ∧
      Calls (job []) [] [runner] jobType "run" ["run"] .field ∧
      Calls (job [] [runnerImpl]) [] [runner] jobType "run" ["run"] (.impl runner) := by
  refine ⟨by decide, .field (job_unseen (by decide)) (no_gives rfl) (by simp),
    .impl (job_unseen (by decide))
      ⟨by simp, .inl ⟨runnerImpl, by simp [job], rfl, rfl, by simp [runnerImpl]⟩⟩ ?_⟩
  exact fun t h => by simpa using h.1

/-! ## An impl that makes a call ambiguous -/

/-- With `run` from a trait of the caller's own, an added impl of `Runner` gives the call
two methods (traits.ambiguous-methods, versions.minor-changes-that-break). -/
theorem ambiguous_impl :
    let mine : ModName × String := (["main"], "Mine")
    let own : List OwnImpl := [⟨mine, jobType, "run"⟩]
    (job []).api.change (job [] [runnerImpl]).api = .minor ∧
      Calls (job []) own [mine, runner] jobType "run" [] (.impl mine) ∧
      ∀ c, ¬Calls (job [] [runnerImpl]) own [mine, runner] jobType "run" [] c := by
  refine ⟨by decide, .impl (job_unseen (by decide)) ⟨by simp, .inr (by simp)⟩ ?_, ?_⟩
  · rintro t ⟨_, ⟨k, hk, _⟩ | h⟩
    · simp [job] at hk
    · simpa using h
  · have h1 : (job [] [runnerImpl]).gives [⟨(["main"], "Mine"), jobType, "run"⟩]
        [(["main"], "Mine"), runner] jobType "run" (["main"], "Mine") :=
      ⟨by simp, .inr (by simp)⟩
    have h2 : (job [] [runnerImpl]).gives [⟨(["main"], "Mine"), jobType, "run"⟩]
        [(["main"], "Mine"), runner] jobType "run" runner :=
      ⟨by simp, .inl ⟨runnerImpl, by simp [job], rfl, rfl, by simp [runnerImpl]⟩⟩
    intro c h
    have none : named ((job [] [runnerImpl]).membersOf jobType) .value "run" = none := by decide
    cases h with
    | inherent hi _ _ => rw [none] at hi; cases hi
    | impl _ _ hone => exact absurd ((hone _ h1).trans (hone _ h2).symm) (by decide)
    | field _ hno _ => exact hno _ h2

/-! ## A member that clashes with a caller's impl -/

/-- The caller implements a trait of its own, with a method `run`, for `geo.Job`. A `pub`
inherent `run`, which needs a new minor version, is E0308 at the caller's impl. A private one,
which needs nothing, clashes with nothing of another package's (traits.name-clashes,
versions.minor-changes-that-break, program.visibility). -/
theorem clashing_member :
    let c : Caller String := { own := [⟨(["main"], "Mine"), jobType, "run"⟩] }
    (job []).api.change (job [privateFn "run" "fn(self)"]).api = .patch ∧
      c.Checks (job []) ∧ ¬c.Checks (job [pubFn "run" "fn(self)"]) ∧
      c.Checks (job [privateFn "run" "fn(self)"]) := by
  refine ⟨by decide, ⟨by simp, by simp, by simp, by simp, ?_, by simp, by decide, by decide⟩,
    fun h => ?_, ⟨by simp, by simp, by simp, by simp, ?_, by simp, by decide, by decide⟩⟩
  · intro o ho
    simp only [List.mem_singleton] at ho
    subst ho
    exact job_unseen (by decide)
  · have := h.own _ (List.mem_singleton.mpr rfl) (pubFn "run" "fn(self)") (by decide)
    exact absurd this (by decide)
  · intro o ho
    simp only [List.mem_singleton] at ho
    subst ho
    exact job_unseen (by decide)

/-! ## A proof that a version loses -/

/-- `geo.at` has the fact `panic` for an index, which verification proves safe or not. -/
def proving (proved : List Fact) : Package String :=
  geo [⟨"at", .fn, true, .fn "fn(i64)" { has := [.panic], proved }⟩]

/-- A caller limited by `without panic`. -/
def limited : Caller String :=
  onePath ["geo"] ["geo"] ["at"] [] (pubFn "at" "fn(i64)") (.fn "fn(i64)" [.panic] false)

/-- A version that loses the proof has the API of the one before it, so it needs nothing,
and a caller's limit fails (versions.lost-proofs, versions.facts-without-proofs). -/
theorem lost_proof :
    (proving [.panic]).api.change (proving []).api = .patch ∧
      limited.Checks (proving [.panic]) ∧ ¬limited.Checks (proving []) := by
  refine ⟨by decide, ⟨?_, by simp [limited, onePath], by simp [limited, onePath], by
    simp [limited, onePath], by simp [limited, onePath], by simp [limited, onePath], by
    decide, by decide⟩, fun h => ?_⟩
  · intro u hu
    simp only [limited, onePath, List.mem_singleton] at hu
    subst hu
    exact ⟨⟨"at", .fn, true, .fn "fn(i64)" { has := [.panic], proved := [.panic] }⟩, by
      decide, rfl, rfl, rfl, by simp [Decl.meets, Facts.within]⟩
  · obtain ⟨i, hi, _, _, _, hn⟩ := h.paths _ (List.mem_singleton.mpr rfl)
    have : walk (proving []).modules.items (proving []).modules.isNamespace outside .value
      ["geo"] ["at"] = .item ["geo"] ⟨"at", .fn, true, .fn "fn(i64)" { has := [.panic] }⟩
        [] := by decide
    rw [this] at hi
    obtain ⟨_, rfl, _⟩ := Meaning.item.inj hi
    exact absurd (hn.2.1 .panic (by simp) (by simp)) (by simp)

end Stilt.Names.Breaks
