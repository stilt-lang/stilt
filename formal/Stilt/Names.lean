import Stilt.Names.Modules
import Stilt.Names.Scope
import Stilt.Names.Uses
import Stilt.Names.Stable
import Stilt.Names.ScopeExamples
import Stilt.Names.CyclePlaces
import Stilt.Names.Signatures
import Stilt.Names.Tiers
import Stilt.Names.Sorted
import Stilt.Names.Tests
import Stilt.Names.Grants
import Stilt.Names.Effects
import Stilt.Names.Broken
import Stilt.Names.Hash
import Stilt.Names.Packages
import Stilt.Names.Numbers
import Stilt.Names.Selection
import Stilt.Names.Editions
import Stilt.Names.Added
import Stilt.Names.Api
import Stilt.Names.Callers
import Stilt.Names.Compatible
import Stilt.Names.CompatibleCalls
import Stilt.Names.Releases
import Stilt.Names.History
import Stilt.Names.Published
import Stilt.Names.Same
import Stilt.Names.Meanings
import Stilt.Names.Needed
import Stilt.Names.Outside
import Stilt.Names.Breaks
import Stilt.Names.Pins
import Stilt.Names.Copies
import Stilt.Names.Impls
import Stilt.Names.Methods
import Stilt.Names.Patterns
import Stilt.Names.Rows
import Stilt.Names.RowNames
import Stilt.Names.Written
import Stilt.Names.Repeats
import Stilt.Names.Bodies
import Stilt.Names.Meets
import Stilt.Names.Report
import Stilt.Names.Located
import Stilt.Names.Streams
import Stilt.Names.Statuses
import Stilt.Names.Arrives
import Stilt.Names.Manifests
import Stilt.Names.FixedFacts
import Stilt.Names.Reasons
import Stilt.Names.Unseen
import Stilt.Catches

/-!
# Programs, packages and versions

The model of chapters 4 and 21 of the Reference, and of what chapters 10, 11 and 12 say of
names, signatures and reports: what a name means in a program of modules and packages, and what
stays true when a module, a package or an edition changes. It stands
apart from the model of the language: its items are names, kinds and signatures, and no
file here runs a Stilt program.

- **Names.** `Modules` (the names of modules, one for each in a package's view), `Scope`
  (what a path names, and that it is one item at most), `Uses` (the errors of `use`, and
  what must be qualified), `Stable` (an added item changes no other module's names, under
  two conditions, and why each is needed), `Unseen` (what a module keeps private changes no
  path of another), `Signatures` (E0214), `Places` (which error a name gives where it doesn't
  fit), `Patterns` (a pattern names a variant through the type that it matches).
- **Traits.** `Impls` (the orphan rule makes one impl for a type enough to check module by
  module), `Methods` (what a call names, that it has one candidate, and that no private trait
  changes it).
- **Text.** `Written` (what the grammar has no place for: an empty `<>`, an alias, a reason
  beside a guard), `Rows` (which function type a row belongs to), `RowNames` (the names in a
  row, and rows that meet), `Repeats` (names given twice, limits as sets, reports made once).
- **Checking.** `Cycles` (modules without a cycle are checked in any order that they allow,
  with one result), `CyclePlaces` (each group of modules in a cycle has one error, at one place),
  `Tiers` (a module's tier is the least that allows what it uses).
- **Running.** `Tests` (the order and results of tests), `Broken`, `Bodies` and `Meets` (a
  program with errors: what its run does, which bodies an error is in, and that the others mean
  what they would without it), `Report` (a panic's report, read back), `Located` (its line and
  column name one place), `Streams` (when what a
  program prints is out), `Statuses` (what an exit status tells), `Grants` and `Effects` (what a
  manifest grants, and that nothing else runs).
- **Packages.** `Hash` (content hashes), `Packages` (names of dependencies, filling in),
  `Arrives` (the entry that an error about a package is at), `Manifests` (one mistake in an entry
  is one error).
- **Editions.** `Editions` (renames and `stilt migrate`), `Added` (methods that yield).
- **Versions.** `Numbers` and `Selection` (the version selected), `Api` (the change that a
  version needs), `Callers`, `Compatible` and `CompatibleCalls` (a change that needs no new
  major version breaks no caller that it leaves alone), `Meanings` (it gives no caller's code
  another meaning, those that it breaks included), `Breaks` (the callers that it breaks, and
  the names that a new major version would take over), `Needed` (what each new major version is
  for), `Same` and `Outside` (when an API is the same, and what is in none), `Releases`,
  `History` and `Published` (versions one after another, and those of a repository).
- **Docs and warnings.** `Pins` (`docs.lock` and stale docs), `Copies`, `Fixes` and `FixedFacts`
  (duplicate bodies, and that the fix keeps every value and every fact), `Reasons` (a catch-all
  that forgets its error).
  `Stilt.Catches`, of the calculus, has the `try` that catches nothing.

What the two chapters say of files, repositories, commands and reports is outside the
model.
-/
