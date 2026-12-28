import Stilt.Library.Base
import Stilt.Library.CaseMapping
import Stilt.Library.Clock.Calendar
import Stilt.Library.Clock.Durations
import Stilt.Library.Clock.Intervals
import Stilt.Library.Clock.Reading
import Stilt.Library.Clock.Rfc3339
import Stilt.Library.Clock.Times
import Stilt.Library.Collections.Deque
import Stilt.Library.Collections.Heap
import Stilt.Library.Commands
import Stilt.Library.Encoding.Base64
import Stilt.Library.Encoding.Base64Text
import Stilt.Library.Encoding.Hex
import Stilt.Library.Encoding.Utf8
import Stilt.Library.Encoding.Utf8Text
import Stilt.Library.Hashing
import Stilt.Library.Http.Chunks
import Stilt.Library.Http.Connections
import Stilt.Library.Http.Errors
import Stilt.Library.Http.Messages
import Stilt.Library.Http.Parts
import Stilt.Library.Http.Source
import Stilt.Library.Http.Url
import Stilt.Library.Iterators
import Stilt.Library.Json.Decimals
import Stilt.Library.Json.Errors
import Stilt.Library.Json.Escapes
import Stilt.Library.Json.Floats
import Stilt.Library.Json.Grammar
import Stilt.Library.Json.Local
import Stilt.Library.Json.Parse
import Stilt.Library.Json.Parts
import Stilt.Library.Json.Position
import Stilt.Library.Json.Reader
import Stilt.Library.Json.Render
import Stilt.Library.Json.RoundTrip
import Stilt.Library.Json.Rounding
import Stilt.Library.Json.Scan
import Stilt.Library.Json.Shapes
import Stilt.Library.Json.Strings
import Stilt.Library.Json.Texts
import Stilt.Library.Lists.Calls
import Stilt.Library.Lists.Changes
import Stilt.Library.Lists.PopAt
import Stilt.Library.Lists.Searching
import Stilt.Library.Lists.Slices
import Stilt.Library.Lists.Sort
import Stilt.Library.Lists.Source
import Stilt.Library.Lists.Sums
import Stilt.Library.Lists.Values
import Stilt.Library.Loops
import Stilt.Library.Maps.Functions
import Stilt.Library.Maps.Natives
import Stilt.Library.Math
import Stilt.Library.Net.Scopes
import Stilt.Library.Options
import Stilt.Library.Padding
import Stilt.Library.Paths
import Stilt.Library.Random
import Stilt.Library.Regex.Adding
import Stilt.Library.Regex.Choices
import Stilt.Library.Regex.Classes
import Stilt.Library.Regex.Code
import Stilt.Library.Regex.Compiled
import Stilt.Library.Regex.Escape
import Stilt.Library.Regex.Find
import Stilt.Library.Regex.Language
import Stilt.Library.Regex.Machine
import Stilt.Library.Regex.Nesting
import Stilt.Library.Regex.Order
import Stilt.Library.Regex.Parse
import Stilt.Library.Regex.Program
import Stilt.Library.Regex.Quantifiers
import Stilt.Library.Regex.Reach
import Stilt.Library.Regex.Replace
import Stilt.Library.Regex.Search
import Stilt.Library.Regex.Size
import Stilt.Library.Sets
import Stilt.Library.Shuffling
import Stilt.Library.Specs
import Stilt.Library.Text
import Stilt.Library.Unicode
import Stilt.Hashes
import Stilt.SharedValue

/-!
# The functions of the standard library

The functions that `std/` writes in Stilt, as functions on values, and what chapter 17 of the
Reference says of them. Each definition follows its source: the same loops, the same tests in
the same order, and the same calls of the same helpers. So what is proved of it is proved of
the source, as far as the two agree, which nothing here checks. Three rules hold everywhere:

* a callback computes in any lawful monad, so a theorem holds of callbacks that raise, change
  a state or record their calls (std.callbacks);
* a panic is a result, `Except Panic`, and an operator on the caller's integers is checked as
  the calculus checks it, so a function that has no `Except` can't panic;
* a loop that the source ends by its data takes turns, with a theorem that it needs no more.

These modules import the calculus for its integer types and its panics, and no theorem of the
calculus rests on them. What reaches a file, a process, the network or the clock isn't a
function of its arguments, and isn't here: `std.fs` has its path functions, `std.process` the
commands it builds, `std.http` the bytes it writes and reads, and `std.clock` its durations and
times.

Two files state what holds of `std` whatever its source: `Stilt.Hashes`, that equal values have
equal hashes, and `Stilt.SharedValue`, that every copy of a `Shared` sees a write to it.
-/
