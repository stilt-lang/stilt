import Stilt.Builds.Symbols

/-!
# A C function on WebAssembly, called through a declaration that differs

A processor passes what a declaration says, and the C function takes what it finds. A WebAssembly
module doesn't run unless each call has the types of its function. So a build for `wasm32-wasip1`
puts an adapter between the two, which this file states: `call`, for the types of the declaration
and those of the function that the C library defines.

Whatever the two are, the function gets arguments of its own types, and the caller a result of the
declared one (`fits_typed`, `back_typed`). Where they agree, the adapter changes nothing
(`call_same`). `call_ends` says when a call ends the program instead.
-/

namespace Stilt

namespace Builds

/-- The types of WebAssembly's values. -/
inductive WasmTy where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

/-- The type of a number, a `bool` or an address there (c.linked-functions). -/
def Scalar.wasm : Scalar → WasmTy
  | .i8 | .i16 | .i32 | .u8 | .u16 | .u32 | .bool | .address => .i32
  | .i64 | .u64 => .i64
  | .f32 => .f32
  | .f64 => .f64

/-- The types of a function. -/
structure WasmSig where
  params : List WasmTy
  result : Option WasmTy := none
  deriving DecidableEq, Repr

/-- Those that a declaration gives its function. -/
def Declaration.wasm (f : Declaration) : WasmSig :=
  ⟨(f.params.filterMap passed).map Scalar.wasm, (passed f.result).map Scalar.wasm⟩

namespace Linked

/-- A value, with its type. -/
structure WasmVal where
  type : WasmTy
  bits : Nat
  deriving DecidableEq, Repr

def WasmVal.zero (t : WasmTy) : WasmVal := ⟨t, 0⟩

/-- The arguments that a function of the types `ps` gets of a call with `args`: those that both
have, in order, and `0` for each that only the function has (c.linked-functions). None when one
that both have is of another type. -/
def fits : List WasmTy → List WasmVal → Option (List WasmVal)
  | [], _ => some []
  | ps, [] => some (ps.map .zero)
  | p :: ps, a :: args => if a.type = p then (fits ps args).map (a :: ·) else none

/-- What the caller gets of the function's result: nothing when its declaration has no result, and
`0` when only the declaration has one (c.linked-functions). -/
def back : Option WasmTy → Option WasmVal → Option WasmVal
  | none, _ => none
  | some t, none => some (.zero t)
  | some _, some r => some r

/-- Whether an argument or a result that both have is of another type in each. -/
def Clash (d f : WasmSig) : Prop :=
  (∃ (i : Nat) (t u : WasmTy), d.params[i]? = some t ∧ f.params[i]? = some u ∧ t ≠ u) ∨
    ∃ t u : WasmTy, d.result = some t ∧ f.result = some u ∧ t ≠ u

/-- **A call of a function of the types `f`, through a declaration of the types `d`**: `run` is what
the function does to the memory `σ`, and `none` is the end of the program, before the function
runs. It goes by this declaration alone, whatever others the program has (c.linked-functions).

Missing from c.linked-functions: a function that the C library doesn't define, and the lines that
the build writes for the calls that end the program. -/
def call {σ : Type} (d f : WasmSig) (run : List WasmVal → σ → Option WasmVal × σ)
    (args : List WasmVal) (s : σ) : Option (Option WasmVal × σ) :=
  match d.result, f.result with
  | some t, some u => if t = u then go else none
  | _, _ => go
where
  go : Option (Option WasmVal × σ) := (fits f.params args).map fun as =>
    let r := run as s
    (back d.result r.1, r.2)

/-- **The function gets arguments of its own types**, as many as it takes. -/
theorem fits_typed : ∀ {ps : List WasmTy} {args as : List WasmVal}, fits ps args = some as →
    as.map (·.type) = ps
  | [], _, _, h => by unfold fits at h; cases h; rfl
  | p :: ps, [], _, h => by
    unfold fits at h; cases h
    simp [WasmVal.zero, Function.comp_def]
  | p :: ps, a :: args, _, h => by
    unfold fits at h
    split at h
    · rename_i ha
      obtain ⟨as, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.map_cons, fits_typed hs, ha]
    · cases h

/-- **The caller gets a result of the type that it declares**, or none when it declares none: from a
function whose result is of its own type, when the two types don't clash. -/
theorem back_typed {d f : WasmSig} (hc : ¬ Clash d f) {r : Option WasmVal}
    (hr : r.map (·.type) = f.result) : (back d.result r).map (·.type) = d.result := by
  cases hd : d.result with
  | none => rfl
  | some t =>
    cases r with
    | none => rfl
    | some r =>
      exact congrArg some (Classical.byContradiction fun hn =>
        hc (.inr ⟨t, r.type, hd, hr.symm, fun he => hn he.symm⟩))

/-- **Where the declaration has the function's types, the call is the function's**: it gets the
arguments as they are, and the caller its result. -/
theorem fits_same : ∀ {args : List WasmVal}, fits (args.map (·.type)) args = some args
  | [] => rfl
  | a :: args => by simp [fits, fits_same]

theorem call_same {σ : Type} {f : WasmSig} {run : List WasmVal → σ → Option WasmVal × σ}
    (hr : ∀ as s, (run as s).1.map (·.type) = f.result) {args : List WasmVal}
    (ha : args.map (·.type) = f.params) (s : σ) : call f f run args s = some (run args s) := by
  have hb : back f.result (run args s).1 = (run args s).1 := by
    have := hr args s
    cases h : (run args s).1 with
    | none => rw [h] at this; rw [← this]; rfl
    | some r => rw [h] at this; rw [← this]; rfl
  have hg : call.go f f run args s = some (run args s) := by
    unfold call.go; rw [← ha, fits_same]; simp [hb]
  unfold call
  split
  · rename_i h h'; rw [h] at h'; cases h'; simp [hg]
  · exact hg

theorem fits_none : ∀ {ps : List WasmTy} {args : List WasmVal}, fits ps args = none ↔
    ∃ (i : Nat) (t u : WasmTy), (args.map (·.type))[i]? = some t ∧ ps[i]? = some u ∧ t ≠ u
  | [], args => by simp [fits]
  | p :: ps, [] => by simp [fits]
  | p :: ps, a :: args => by
    unfold fits
    by_cases ha : a.type = p
    · rw [ite_eq_left ha, Option.map_eq_none_iff, fits_none]
      constructor
      · rintro ⟨i, t, u, h⟩; exact ⟨i + 1, t, u, by simpa using h⟩
      · rintro ⟨i, t, u, h, h', hn⟩
        cases i with
        | zero => simp at h h'; exact absurd (h.symm.trans (ha.trans h')) hn
        | succ i => exact ⟨i, t, u, by simpa using h, by simpa using h', hn⟩
    · rw [ite_eq_right ha]
      exact ⟨fun _ => ⟨0, a.type, p, by simp, by simp, ha⟩, fun _ => rfl⟩

/-- **A call ends the program exactly when a type that both have is another in each**
(c.linked-functions). That is known without the arguments' values, so when the program is built. -/
theorem call_ends {σ : Type} {d f : WasmSig} {run : List WasmVal → σ → Option WasmVal × σ}
    {args : List WasmVal} (ha : args.map (·.type) = d.params) (s : σ) :
    call d f run args s = none ↔ Clash d f := by
  have hg : call.go d f run args s = none ↔
      ∃ (i : Nat) (t u : WasmTy), d.params[i]? = some t ∧ f.params[i]? = some u ∧ t ≠ u := by
    unfold call.go; rw [Option.map_eq_none_iff, fits_none, ha]
  unfold call Clash
  split
  · rename_i t u ht hu
    by_cases h : t = u
    · rw [ite_eq_left h, hg]
      refine ⟨.inl, fun h' => h'.resolve_right ?_⟩
      rintro ⟨t', u', ht', hu', hn⟩
      rw [ht] at ht'; rw [hu] at hu'; cases ht'; cases hu'; exact hn h
    · rw [ite_eq_right h]
      exact ⟨fun _ => .inr ⟨t, u, ht, hu, h⟩, fun _ => rfl⟩
  · rename_i hno
    rw [hg]
    exact ⟨.inl, fun h => h.resolve_right fun ⟨t, u, ht, hu, _⟩ => hno t u ht hu⟩

/-! ## Examples -/

/-- `strlen`, whose `size_t` is 32 bits there. -/
def strlen : WasmSig := ⟨[.i32], some .i32⟩

/-- Its declaration with the result `t`. -/
def lengthAs (t : IntTy) : Declaration :=
  ⟨['s', 't', 'r', 'l', 'e', 'n'], none, [.str], .plain (.int t)⟩

-- Declared with a `u32`, `strlen` is called as it is. With a `u64`, right on a 64-bit machine, its
-- call ends the program.
example : (lengthAs .u32).wasm = strlen ∧ ¬ Clash (lengthAs .u32).wasm strlen ∧
    Clash (lengthAs .u64).wasm strlen :=
  ⟨rfl, by rintro (⟨i, t, u, h, h', hn⟩ | ⟨t, u, h, h', hn⟩)
           · exact hn (Option.some.inj (h.symm.trans h'))
           · exact hn (Option.some.inj (h.symm.trans h')),
    .inr ⟨.i64, .i32, rfl, rfl, by decide⟩⟩
-- `printf` takes one more `i32`, the address of its further arguments: 0 when the declaration has
-- the format alone. A number declared after the format is taken for that address.
example : fits [.i32, .i32] [⟨.i32, 1024⟩] = some [⟨.i32, 1024⟩, ⟨.i32, 0⟩] ∧
    fits [.i32, .i32] [⟨.i32, 1024⟩, ⟨.i32, 7⟩] = some [⟨.i32, 1024⟩, ⟨.i32, 7⟩] := by decide
-- An argument that the function doesn't have isn't passed, and a result that it doesn't have is 0.
example : fits [.i32] [⟨.i32, 1⟩, ⟨.f64, 2⟩] = some [⟨.i32, 1⟩] ∧
    back (some .i64) none = some ⟨.i64, 0⟩ ∧ back none (some ⟨.i32, 5⟩) = none := by decide

end Linked

end Builds

end Stilt
