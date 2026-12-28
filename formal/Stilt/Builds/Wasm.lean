/-!
# How a WebAssembly module ends

WASI preview 1's `proc_exit` takes a status below 126 only. A module ends with 134 by a trap, which
the reference runtime gives that status, and with any other status by `proc_exit`
(wasm.exit-statuses).
-/

namespace Stilt

namespace Builds

/-- The status under the reference runtime of a module that ends with the status `code`
(wasm.exit-statuses).

Missing from wasm.exit-statuses: the runtime's reports on stderr. -/
def wasmStatus (code : Nat) : Nat :=
  if code = 134 then 134 else if code < 126 then code else 1

/-- **Which statuses a module keeps.** -/
theorem wasmStatus_same (code : Nat) : wasmStatus code = code ↔ code < 126 ∨ code = 134 := by
  unfold wasmStatus
  split
  · omega
  · split <;> omega

/-- `exit` with the codes that the toolchain's tests give it. -/
example : wasmStatus 125 = 125 ∧ wasmStatus 126 = 1 ∧ wasmStatus 134 = 134 ∧
    wasmStatus 255 = 1 := by decide

/-- Of the statuses of program.exit-statuses, a module keeps those of `main`'s return, a raise, a
panic, an abort and an error. It can't keep the 141 of a standard output found closed. -/
example : [0, 1, 101, 134, 2].map wasmStatus = [0, 1, 101, 134, 2] ∧ wasmStatus 141 = 1 := by decide

end Builds

end Stilt
