import Stilt.Names.History
import Stilt.Names.Meanings

/-!
# What a version breaks, and what it would take over

Each section has two versions of a package `geo`, the change that versions.change-needed asks
between them, computed, and a caller that checked against the first.

The changes that need only a new minor version and break a caller are those of
versions.minor-changes-that-break: an added item that hides a child module (`hidden_child`), an
added impl that makes a call ambiguous (`ambiguous_impl`), an added function that clashes with one
of a trait that a dependent implements (`clashing_member`), one without `self` that takes the calls
of a field (`plain_beside_field`), and a method that takes a query of `std.meta` (`taken_query`).
Each is an error in the caller, as `same_meaning` proves of them all, so each condition of
`compatible` is needed. A bound test isn't: it asks what the version has, and goes on without an
error (`bound_test`).

The changes that would give a caller's code another meaning need a new major version: a type added
beside a constant of its name (`shadowed_constant`), a method beside a field of its name, from an
inherent impl or from a trait's (`shadowed_field`, `shadowed_field_impl`), and a `shape` without
`self` (`shadowed_query`). So do those that an impl gains or loses with a trait of another package
(`gained_with_trait`).

An item or a member that is private, which is no part of the API (versions.outside-api), does none
of this: the caller checks against it with the meaning that it had (program.visibility).
-/

namespace Stilt.Names.Breaks

/-- An item that isn't a function, or is private. -/
def shape (name : String) (kind : Kind) (s : Sig) (isPub := true) :
    Item (Decl Sig) := ⟨name, kind, isPub, .shape s⟩

/-- A function with `self`, one without, and a private one. -/
def method (name : String) : Item (Decl Sig) := ⟨name, .fn, true, .fn ⟨"fn(self)", true, []⟩ {}⟩
def plain (name : String) : Item (Decl Sig) := pubFn name "fn()"
def privateFn (name : String) (sig : Sig) : Item (Decl Sig) := ⟨name, .fn, false, .fn sig {}⟩

/-- A caller of the package whose only code is a path. -/
def onePath (start home : ModName) (path rest : List String) (i : Item (Decl Sig))
    (need : Need Sig) : Caller Sig :=
  { paths := [⟨start, path, .value, home, i.name, i.kind, rest, need⟩] }

/-! ## An item that hides a child module -/

/-- `geo.flat.area` is a function of the module `geo.flat`. -/
def child (items : List (Item (Decl Sig))) : Package Sig :=
  { modules := [⟨["geo"], pubFn "len" "fn()" :: items, []⟩,
      ⟨["geo", "flat"], [pubFn "area" "fn()"], []⟩] }

def childCaller : Caller Sig :=
  onePath ["geo"] ["geo", "flat"] ["flat", "area"] [] (pubFn "area" "fn()") (.fn "fn()" [] false)

/-- A `pub` function `flat` in `geo` needs a new minor version and breaks a caller of
`geo.flat.area`. A private one needs nothing, and the caller's path goes on past it
(versions.minor-changes-that-break, versions.outside-api, program.child-modules). -/
theorem hidden_child :
    (child []).api.change (child [pubFn "flat" "fn()"]).api = .minor ∧
      (child []).api.change (child [privateFn "flat" "fn()"]).api = .patch ∧
      childCaller.Checks (child []) ∧ ¬childCaller.Checks (child [pubFn "flat" "fn()"]) ∧
      childCaller.Checks (child [privateFn "flat" "fn()"]) := by
  have checks (Q : Package Sig) (hw : walk Q.modules.items Q.modules.isNamespace outside
      .value ["geo"] ["flat", "area"] = .item ["geo", "flat"] (pubFn "area" "fn()") [])
      (how : Q.own = []) : childCaller.Checks Q := by
    refine ⟨?_, by simp [childCaller, onePath], by simp [childCaller, onePath], by
      simp [childCaller, onePath], by simp [childCaller, onePath], by
      simp [childCaller, onePath], by simp [childCaller, onePath], by
      simp [how, childCaller, onePath]⟩
    intro u hu
    simp only [childCaller, onePath, List.mem_singleton] at hu
    subst hu
    exact ⟨pubFn "area" "fn()", hw, rfl, rfl, rfl, by
      simp [pubFn, Decl.meets, Facts.within]⟩
  refine ⟨by decide, by decide, checks _ (by decide) rfl, fun h => ?_,
    checks _ (by decide) rfl⟩
  · obtain ⟨i, hi, _⟩ := h.paths _ (List.mem_singleton.mpr rfl)
    exact absurd hi (by simp [show walk (child [pubFn "flat" "fn()"]).modules.items
      (child [pubFn "flat" "fn()"]).modules.isNamespace outside .value ["geo"]
      ["flat", "area"] = .wrongKind by decide])

/-! ## A type beside a constant of its name -/

/-- `geo.Origin` is a constant, a `Point`, and `geo.Origin.norm()` calls its method. -/
def constant (items : List (Item (Decl Sig))) : Package Sig :=
  geo ([shape "Point" .type "{ x: i64 }", shape "Origin" .const "Point"] ++ items)

/-- An added type `Origin` takes the path `geo.Origin.norm` from the constant: its member `norm` is
then a function of the type, and nothing says that the path changed. So it needs a new major
version. A private type needs nothing, and takes nothing, and a type of another name needs a new
minor version (versions.change-needed, declarations.name-lookup, program.visibility). -/
theorem shadowed_constant :
    let look (Q : Package Sig) := walk Q.modules.items Q.modules.isNamespace outside
      .value ["geo"] ["Origin", "norm"]
    (constant []).api.change (constant [shape "Origin" .type "{}"]).api = .major ∧
      (constant []).api.change (constant [shape "Origin" .type "{}" false]).api = .patch ∧
      (constant []).api.change (constant [shape "Axis" .type "{}"]).api = .minor ∧
      look (constant []) = .item ["geo"] (shape "Origin" .const "Point") ["norm"] ∧
      look (constant [shape "Origin" .type "{}"]) =
        .item ["geo"] (shape "Origin" .type "{}") ["norm"] ∧
      look (constant [shape "Origin" .type "{}" false]) =
        .item ["geo"] (shape "Origin" .const "Point") ["norm"] := by
  decide

/-! ## A function of the name of a field -/

/-- `geo.Job` is a record, whose fields `calls` a call can call, and `geo.Runner` a trait. -/
def job (calls : List String) (members : List (Item (Decl Sig)))
    (impls : List (Impl Sig) := []) : Package Sig :=
  { modules := [⟨["geo"], [shape "Job" .type ⟨"{ … }", false, calls⟩,
      ⟨"Runner", .trait, true, .trait "" [⟨"run", ⟨"fn(self)", true, []⟩, none⟩]⟩], []⟩]
    members := members.map fun i => ⟨["geo"], "Job", i⟩
    impls := impls }

/-- The type and the trait of the examples, by their addresses. -/
def jobType : ModName × String := (["geo"], "Job")
def runner : ModName × String := (["geo"], "Runner")

def runnerImpl (type : ModName × String := jobType) : Impl Sig :=
  ⟨runner, type, "Runner for Job", [("run", {})], []⟩

theorem no_gives {Q : Package Sig} (h : Q.impls = []) {scope : List (ModName × String)}
    {m : String} (t : ModName × String) : ¬Q.gives [] scope jobType m t := by
  rintro ⟨_, ⟨k, hk, _⟩ | h'⟩
  · simp [h] at hk
  · cases h'

/-- The type's members, where it has no `pub` function of a name. -/
theorem job_unseen {calls : List String} {members : List (Item (Decl Sig))}
    {impls : List (Impl Sig)} {m : String}
    (h : ∀ i ∈ (job calls members impls).membersOf jobType, i.name = m → i.isPub = false) :
    (job calls members impls).NoneSeen jobType m := fun i hi => by
  simp [h i (named_mem hi).1 (named_mem hi).2.1]

/-- A caller's `j.run()` calls the field. An added method `run` takes the call, which would then
run something else, so it needs a new major version. A private one needs nothing, and leaves the
call to the field. A type that has no such field, or that the version adds as well, needs a new
minor version for it (versions.change-needed, traits.method-resolution, program.visibility). -/
theorem shadowed_field :
    (job ["run"] []).api.change (job ["run"] [method "run"]).api = .major ∧
      (job ["run"] []).api.change (job ["run"] [privateFn "run" "fn()"]).api = .patch ∧
      (job [] []).api.change (job [] [method "run"]).api = .minor ∧
      (geo []).api.change (job ["run"] [method "run"]).api = .minor ∧
      Calls (job ["run"] []) [] [] jobType "run" .field ∧
      Calls (job ["run"] [method "run"]) [] [] jobType "run" .inherent ∧
      Calls (job ["run"] [privateFn "run" "fn()"]) [] [] jobType "run" .field :=
  ⟨by decide, by decide, by decide, by decide,
    .field (job_unseen (by decide)) (no_gives rfl) (by decide),
    .inherent (i := method "run") (by decide) rfl (by decide) rfl rfl,
    .field (job_unseen (by decide)) (no_gives rfl) (by decide)⟩

/-- An impl of a trait that the caller has in scope takes the call too, and needs a new major
version: for a type of the package, and for one of another package, `pool.Job`, whose field `run`
is known from there. -/
theorem shadowed_field_impl :
    (job ["run"] []).api.change (job ["run"] [] [runnerImpl]).api = .major ∧
      (job [] []).api.change (job [] [] [runnerImpl]).api = .minor ∧
      (job [] []).api.change (job [] [] [runnerImpl (["pool"], "Job")]).api = .major ∧
      Calls (job ["run"] []) [] [runner] jobType "run" .field ∧
      Calls (job ["run"] [] [runnerImpl]) [] [runner] jobType "run" (.impl runner) := by
  refine ⟨by decide, by decide, by decide,
    .field (job_unseen (by decide)) (no_gives rfl) (by decide),
    .impl (job_unseen (by decide))
      ⟨by simp, .inl ⟨runnerImpl, by simp [job], rfl, rfl, by simp [runnerImpl]⟩⟩ ?_ ?_⟩
  · exact fun t h => by simpa using h.1
  · intro k hk _ _
    simp only [job, List.mem_singleton] at hk
    subst hk
    rfl

/-- `geo.Job` with an impl of a trait of another package, `pool.Runner`: a function `unit` and
`more`, written in the impl or the trait's defaults, and those that take no `self`. -/
def runnerJob (more : List String) (plain : List String := []) : Package Sig :=
  job ["run"] [] [⟨(["pool"], "Runner"), jobType, "Runner for Job",
    ("unit", {}) :: more.map (·, {}), "unit" :: plain⟩]

/-- An impl that stays gains and loses functions with its trait. One that takes the calls of a
field, or the queries of `std.meta`, needs a new major version when it is gained, and any other a
new minor one. One that is lost needs a new major version: a call of `run` would be the field's
again (versions.change-needed, versions.api). -/
theorem gained_with_trait :
    (runnerJob []).api.change (runnerJob ["run"]).api = .major ∧
      (runnerJob []).api.change (runnerJob ["name"] ["name"]).api = .major ∧
      (runnerJob []).api.change (runnerJob ["other"]).api = .minor ∧
      (runnerJob ["other"]).api.change (runnerJob []).api = .major ∧
      (runnerJob ["run"]).api.change (runnerJob []).api = .major ∧
      Calls (runnerJob ["run"]) [] [(["pool"], "Runner")] jobType "run"
        (.impl (["pool"], "Runner")) ∧
      Calls (runnerJob []) [] [(["pool"], "Runner")] jobType "run" .field := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    .impl (job_unseen (by decide))
      ⟨by simp, .inl ⟨_, by simp [runnerJob, job]; rfl, rfl, rfl, by simp⟩⟩
      (fun t h => by simpa using h.1) fun k hk _ _ => ?_,
    .field (job_unseen (by decide)) (fun t h => ?_) (by decide)⟩
  · simp only [runnerJob, job, List.mem_singleton] at hk
    subst hk
    rfl
  · obtain ⟨-, ⟨k, hk, -, -, hm⟩ | h⟩ := h
    · simp only [runnerJob, job, List.mem_singleton] at hk
      subst hk
      simp at hm
    · cases h

/-- A function `run` without `self` takes the call and then can't be called so (E0314), which the
caller's check finds. So it needs only a new minor version (versions.minor-changes-that-break,
traits.method-resolution). -/
theorem plain_beside_field :
    (job ["run"] []).api.change (job ["run"] [plain "run"]).api = .minor ∧
      Calls (job ["run"] []) [] [] jobType "run" .field ∧
      ∀ c, ¬Calls (job ["run"] [plain "run"]) [] [] jobType "run" c := by
  refine ⟨by decide, .field (job_unseen (by decide)) (no_gives rfl) (by decide), fun c h => ?_⟩
  have one : named ((job ["run"] [plain "run"]).membersOf jobType) .value "run" =
    some (plain "run") := by decide
  cases h with
  | inherent hi _ _ hd hs =>
      rw [one, Option.some.injEq] at hi
      subst hi
      cases hd
      cases hs
  | impl hn _ _ _ => exact absurd (hn _ one) (by decide)
  | field hn _ _ => exact absurd (hn _ one) (by decide)

/-! ## The queries of `std.meta` -/

/-- `Job.shape()` is the query of `std.meta`. A function `shape` without `self` would be called in
its place, so it needs a new major version. A method `shape` needs a new minor one: the call then
names it and lacks an argument (versions.change-needed, versions.minor-changes-that-break,
meta.shape-and-name). -/
theorem shadowed_query :
    (job [] []).api.change (job [] [plain "shape"]).api = .major ∧
      Queries (job [] []) [] jobType "shape" ∧
      (job [] [plain "shape"]).Plain jobType "shape" :=
  ⟨by decide, ⟨.inl rfl, by decide, job_unseen (by decide), by simp [job], by simp⟩,
    .inl ⟨plain "shape", _, _, by decide, rfl, by decide, rfl, rfl⟩⟩

theorem taken_query :
    let c : Caller Sig := { queries := [(jobType, "shape")] }
    (job [] []).api.change (job [] [method "shape"]).api = .minor ∧
      c.Checks (job [] []) ∧ ¬c.Checks (job [] [method "shape"]) := by
  refine ⟨by decide, ⟨by simp, by simp, by simp, by simp, by simp, ?_, by simp, by decide⟩,
    fun h => ?_⟩
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact shadowed_query.2.1
  · exact absurd ((h.queries _ (List.mem_singleton.mpr rfl)).inherent (method "shape") (by decide))
      (by decide)

/-! ## An impl that makes a call ambiguous -/

/-- With `run` from a trait of the caller's own, an added impl of `Runner` gives the call
two methods (traits.ambiguous-methods, versions.minor-changes-that-break). -/
theorem ambiguous_impl :
    let mine : ModName × String := (["main"], "Mine")
    let own : List OwnImpl := [⟨mine, jobType, "run"⟩]
    (job [] []).api.change (job [] [] [runnerImpl]).api = .minor ∧
      Calls (job [] []) own [mine, runner] jobType "run" (.impl mine) ∧
      ∀ c, ¬Calls (job [] [] [runnerImpl]) own [mine, runner] jobType "run" c := by
  refine ⟨by decide, .impl (job_unseen (by decide)) ⟨by simp, .inr (by simp)⟩ ?_ (by simp [job]),
    ?_⟩
  · rintro t ⟨_, ⟨k, hk, _⟩ | h⟩
    · simp [job] at hk
    · simpa using h
  · have h1 : (job [] [] [runnerImpl]).gives [⟨(["main"], "Mine"), jobType, "run"⟩]
        [(["main"], "Mine"), runner] jobType "run" (["main"], "Mine") :=
      ⟨by simp, .inr (by simp)⟩
    have h2 : (job [] [] [runnerImpl]).gives [⟨(["main"], "Mine"), jobType, "run"⟩]
        [(["main"], "Mine"), runner] jobType "run" runner :=
      ⟨by simp, .inl ⟨runnerImpl, by simp [job], rfl, rfl, by simp [runnerImpl]⟩⟩
    intro c h
    have none : named ((job [] [] [runnerImpl]).membersOf jobType) .value "run" = none := by
      decide
    cases h with
    | inherent hi _ _ _ _ => rw [none] at hi; cases hi
    | impl _ _ hone _ => exact absurd ((hone _ h1).trans (hone _ h2).symm) (by decide)
    | field _ hno _ => exact hno _ h2

/-! ## A member that clashes with a caller's impl -/

/-- The caller implements a trait of its own, with a method `run`, for `geo.Job`. A `pub`
inherent `run`, which needs a new minor version, is E0308 at the caller's impl. A private one,
which needs nothing, clashes with nothing of another package's (traits.name-clashes,
versions.minor-changes-that-break, program.visibility). -/
theorem clashing_member :
    let c : Caller Sig := { own := [⟨(["main"], "Mine"), jobType, "run"⟩] }
    (job [] []).api.change (job [] [method "run"]).api = .minor ∧
      (job [] []).api.change (job [] [privateFn "run" "fn()"]).api = .patch ∧
      c.Checks (job [] []) ∧ ¬c.Checks (job [] [method "run"]) ∧
      c.Checks (job [] [privateFn "run" "fn()"]) := by
  refine ⟨by decide, by decide, ⟨by simp, by simp, by simp, by simp, ?_, by simp, by simp,
    by decide⟩, fun h => ?_, ⟨by simp, by simp, by simp, by simp, ?_, by simp, by simp,
    by decide⟩⟩
  · intro o ho
    simp only [List.mem_singleton] at ho
    subst ho
    exact job_unseen (by decide)
  · exact absurd (h.own _ (List.mem_singleton.mpr rfl) (method "run") (by decide)) (by decide)
  · intro o ho
    simp only [List.mem_singleton] at ho
    subst ho
    exact job_unseen (by decide)

/-! ## A bound that code tests -/

/-- An added impl, which needs a new minor version, makes a bound test `if T: Runner` true for
`geo.Job`, and the caller's code then does something else without an error. The Reference says so:
the test asks what the version selected has (versions.minor-changes-that-break,
meta.bound-tests). -/
theorem bound_test :
    let met (Q : Package Sig) := ∃ k ∈ Q.impls, k.trait = runner ∧ k.type = jobType
    (job [] []).api.change (job [] [] [runnerImpl]).api = .minor ∧
      ¬met (job [] []) ∧ met (job [] [] [runnerImpl]) :=
  ⟨by decide, by simp [job], runnerImpl, by simp [job], rfl, rfl⟩

/-! ## A proof that a version loses -/

/-- `geo.at` has the fact `panic` for an index, which verification proves safe or not. -/
def proving (proved : List Fact) : Package Sig :=
  geo [⟨"at", .fn, true, .fn "fn(i64)" { has := [.panic], proved }⟩]

/-- A caller limited by `without panic`. -/
def limited : Caller Sig :=
  onePath ["geo"] ["geo"] ["at"] [] (pubFn "at" "fn(i64)") (.fn "fn(i64)" [.panic] false)

/-- A version that loses the proof has the API of the one before it, so it needs nothing,
and a caller's limit fails (versions.lost-proofs, versions.facts-without-proofs). -/
theorem lost_proof :
    (proving [.panic]).api.change (proving []).api = .patch ∧
      limited.Checks (proving [.panic]) ∧ ¬limited.Checks (proving []) := by
  refine ⟨by decide, ⟨?_, by simp [limited, onePath], by simp [limited, onePath], by
    simp [limited, onePath], by simp [limited, onePath], by simp [limited, onePath], by
    simp [limited, onePath], by decide⟩, fun h => ?_⟩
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
