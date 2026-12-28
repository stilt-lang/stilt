import Stilt.Builds.Foreign

/-!
# C records and foreign signatures: examples
-/

namespace Stilt

namespace Builds

namespace ForeignExamples

/-- The type whose values are 32-bit integers. -/
def i32 : CTy := .plain (.int .i32)

/-- What each number stands for:
- 0: `type Node = { value: i32, next: c.Ptr<Node> }`;
- 1: `type Database = {}`;
- 2: `type P = { next: c.Ptr<Q> }`, and 3: `type Q = { next: c.Ptr<P>, name: str }`;
- 4: `type Two = { x: i32, more: Array<Two, 2> }`;
- 5: `type Box<T> = { size: i32 }`;
- 6: `type Row = { name: c.Str, counts: Array<i32, 3>, owner: c.Ptr<Database> }`. -/
def records : Records
  | 0 => some { fields := [("value", i32), ("next", .ptr (.named 0))] }
  | 1 => some { fields := [] }
  | 2 => some { fields := [("next", .ptr (.named 3))] }
  | 3 => some { fields := [("next", .ptr (.named 2)), ("name", .plain .str)] }
  | 4 => some { fields := [("x", i32), ("more", .array (.named 4) 2)] }
  | 5 => some { generics := 1, fields := [("size", i32)] }
  | 6 => some { fields := [("name", .str), ("counts", .array i32 3), ("owner", .ptr (.named 1))] }
  | _ => none

/-- C's `struct Node`: `next` stands at 8 where addresses take 8 bytes, and at 4 where they take
4. -/
def node : CType := .record [.one .i32, .one .address]

example : offsets 8 0 [.one .i32, .one .address] = [0, 8] ∧ size 8 node = 16 ∧
    offsets 4 0 [.one .i32, .one .address] = [0, 4] ∧ size 4 node = 8 := by decide

/-- A record whose two fields C holds, held as `cs`. -/
theorem two {P : Nat → Prop} {r : Nat} {f g : String × CTy} {a b : CType}
    (hd : records r = some { fields := [f, g] }) (hf : Held records P f.2 a)
    (hg : Held records P g.2 b) (hc : (CType.record [a, b]).Held) :
    Held records P (.named r) (.record [a, b]) := by
  refine .record hd rfl (fun i h c hi hj => ?_) hc
  match i with
  | 0 => cases hi; cases hj; exact hf
  | 1 => cases hi; cases hj; exact hg
  | i + 2 => simp at hi

/-- **A record that points at itself is a C record.** -/
theorem node_record : CRecord records 0 := by
  refine ⟨(· = 0), ?_, rfl⟩
  rintro _ rfl
  exact ⟨node, two rfl (.plain rfl) (.ptr (.inl rfl)) (by decide)⟩

/-- `Database` is a handle type and no C record: a pointer may point at it, and nothing holds
it. -/
example : Handle records 1 ∧ ¬ CRecord records 1 ∧ CTakes records (.ptr (.named 1)) := by
  refine ⟨rfl, fun h => ?_, .inr rfl⟩
  obtain ⟨fs, hd, hne, _⟩ := cRecord_fields.1 h
  cases hd
  exact hne rfl

/-- `Q` holds a `str`, so it is no C record. -/
theorem q_refused : ¬ CRecord records 3 := fun h => by
  obtain ⟨fs, hd, _, cs, hl, _, hf⟩ := cRecord_fields.1 h
  cases hd
  match cs, hl with
  | [a, b], _ => cases hf 1 _ _ rfl rfl with | plain hs => cases hs

/-- **Nor is `P`, which only points at it**: a pointer that C takes points at what C knows. -/
example : ¬ CRecord records 2 := fun h => by
  obtain ⟨fs, hd, _, cs, hl, _, hf⟩ := cRecord_fields.1 h
  cases hd
  match cs, hl with
  | [a], _ => cases hf 0 _ _ rfl rfl with
    | ptr hp => exact hp.elim q_refused fun h => by cases h

/-- **Nor is `Two`, which holds an array of itself**: no size is that of two more of the same. -/
example : ¬ CRecord records 4 := fun h => by
  obtain ⟨c, hc⟩ := cRecord_iff.1 h
  exact hc.not_inside (.trans (.field (f := ("more", .array (.named 4) 2)) rfl (by simp)) .elem)

/-- A record with generics is neither. -/
example : ¬ CRecord records 5 ∧ ¬ Handle records 5 := by
  refine ⟨fun h => ?_, fun h => by cases h⟩
  obtain ⟨fs, hd, _⟩ := cRecord_fields.1 h
  cases hd

/-- `extern fn next(n: c.Ptr<Node>, name: c.Str, at: i32) -> c.Ptr<Node> / io` is accepted. -/
example : ∀ part, ¬ ForeignSig.Refused records {
      params := [{ type := .ptr (.named 0) }, { type := .str }, { type := i32 }]
      result := .ptr (.named 0)
      row := ⟨true, none, [], [], none⟩ } part := by
  refine ForeignSig.accepted.2 ⟨rfl, rfl, ?_, rfl, .inr (.inl node_record), rfl, rfl, rfl⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨rfl, rfl, .inl node_record⟩
  · exact ⟨rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- `extern fn bad(n: Node, xs: Array<i32, 3>, u: (), inout x: i32) -> inout c.Str / raise<str>`:
C takes a record's address and not the record, and each other part is refused too. -/
example : ∀ part ∈ [ForeignPart.paramType 0, .paramType 1, .paramType 2, .paramName 3, .result,
      .raises], ForeignSig.Refused records {
      params := [{ type := .named 0 }, { type := .array i32 3 }, { type := .plain .unit },
        { inout := true, type := i32 }]
      result := .str
      writes := true
      row := ⟨false, some .str, [], [], none⟩ } part := by
  intro part hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, rfl, rfl, rfl, id⟩
  · exact ⟨_, rfl, rfl, rfl, id⟩
  · exact ⟨_, rfl, rfl, rfl, by simp [CTakes, scalar?]⟩
  · exact ⟨_, rfl, .inl rfl⟩
  · exact .inl rfl
  · rfl

end ForeignExamples

end Builds

end Stilt
