import Stilt.Names.Modules
import Stilt.Names.Scope
import Stilt.Names.Uses
import Stilt.Names.Stable
import Stilt.Names.ScopeExamples
import Stilt.Names.Cycles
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
import Stilt.Names.Needed
import Stilt.Names.Outside
import Stilt.Names.Breaks
import Stilt.Names.Pins
import Stilt.Names.Copies

/-!
# Programs, packages and versions

The model of chapters 4 and 21 of the Reference: what a name means in a program of modules
and packages, and what stays true when a module, a package or an edition changes. It stands
apart from the model of the language: its items are names, kinds and signatures, and no
file here runs a Stilt program.

- **Names.** `Modules` (the names of modules, one for each in a package's view), `Scope`
  (what a path names, and that it is one item at most), `Uses` (the errors of `use`, and
  what must be qualified), `Stable` (an added item changes no other module's names, under
  two conditions, and why each is needed), `Signatures` (E0214).
- **Checking.** `Cycles` (modules without a cycle are checked in any order that they allow,
  with one result), `Tiers` (a module's tier is the least that allows what it uses).
- **Running.** `Tests` (the order and results of tests), `Broken` (a program with errors),
  `Grants` and `Effects` (what a manifest grants, and that nothing else runs).
- **Packages.** `Hash` (content hashes), `Packages` (names of dependencies, filling in).
- **Editions.** `Editions` (renames and `stilt migrate`), `Added` (methods that yield).
- **Versions.** `Numbers` and `Selection` (the version selected), `Api` (the change that a
  version needs), `Callers`, `Compatible` and `CompatibleCalls` (a change that needs no new
  major version breaks no caller that it leaves alone), `Breaks` (the callers that it
  doesn't), `Needed` (what each new major version is for), `Outside` (what is in no API),
  `Releases` and `History` (versions one after another).
- **Docs.** `Pins` (`docs.lock` and stale docs), `Copies` (duplicate bodies).

What the two chapters say of files, repositories, commands and reports is outside the
model.
-/
