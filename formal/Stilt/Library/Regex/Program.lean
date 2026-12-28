import Stilt.Library.Base

/-!
# The programs of regular expressions

The instructions that `emit` of `std.regex` writes for a parsed pattern, and their number,
which `size` bounds (std.regex, std.regex-syntax).

An instruction's address is a natural number. The `-1` that the source writes in a fork or a
jump until it knows the address is 0 here, and the `-1` of a quantifier without an upper bound
is `none`.
-/

namespace Stilt.Library.Regex

inductive Op where
  | cls (ranges : List (Nat × Nat))
  | split (first second : Nat)
  | jump (to : Nat)
  | save (slot : Nat)
  | assert (which : Nat)
  | done
  deriving DecidableEq, Repr

inductive Node where
  | empty
  | chars (ranges : List (Nat × Nat))
  | seq (items : List Node)
  | either (options : List Node)
  | group (index : Nat) (inner : Node)
  | rep (inner : Node) (min : Nat) (max : Option Nat) (greedy : Bool)
  | test (which : Nat)

/-- `choice(take, skip, greedy)`. -/
def choice (take skip : Nat) (greedy : Bool) : Op :=
  if greedy then .split take skip else .split skip take

/-- `for _ in 0..n { f(inout program) }`. -/
def times (f : List Op → List Op) : Nat → List Op → List Op
  | 0, p => p
  | n + 1, p => times f n (f p)

/-- The loop of `repeated` over the copies that each fork to the end, with the addresses of
the forks. -/
def optional (f : List Op → List Op) : Nat → List Op → List Nat → List Op × List Nat
  | 0, p, forks => (p, forks)
  | n + 1, p, forks => optional f n (f (p ++ [.split 0 0])) (forks ++ [p.length])

mutual

/-- `emit(node, inout program)`, as the program it leaves. -/
def emit : Node → List Op → List Op
  | .empty, p => p
  | .chars rs, p => p ++ [.cls rs]
  | .seq items, p => emitSeq items p
  | .either options, p =>
    let r := emitEither options p []
    r.2.foldl (fun q j => q.set j (Op.jump r.1.length)) r.1
  | .group index inner, p => emit inner (p ++ [.save (2 * index)]) ++ [.save (2 * index + 1)]
  | .rep inner min none greedy, p =>
    let p := times (emit inner) min p
    let q := emit inner (p ++ [.split 0 0]) ++ [Op.jump p.length]
    q.set p.length (choice (p.length + 1) q.length greedy)
  | .rep inner min (some max) greedy, p =>
    let r := optional (emit inner) (max - min) (times (emit inner) min p) []
    r.2.foldl (fun q f => q.set f (choice (f + 1) r.1.length greedy)) r.1
  | .test w, p => p ++ [.assert w]

def emitSeq : List Node → List Op → List Op
  | [], p => p
  | item :: items, p => emitSeq items (emit item p)

/-- The loop of `either`, with the addresses of the jumps to the end. -/
def emitEither : List Node → List Op → List Nat → List Op × List Nat
  | [], p, jumps => (p, jumps)
  | [option], p, jumps => (emit option p, jumps)
  | option :: o :: options, p, jumps =>
    let q := emit option (p ++ [.split 0 0])
    emitEither (o :: options)
      ((q ++ [Op.jump 0]).set p.length (.split (p.length + 1) (q.length + 1)))
      (jumps ++ [q.length])

end

mutual

/-- `size(node)`. The source adds without passing the largest `i64`. -/
def size : Node → Nat
  | .empty => 0
  | .chars _ | .test _ => 1
  | .seq items => sizes items
  | .either options => 2 * options.length + sizes options
  | .group _ inner => size inner + 2
  | .rep inner min max _ => (Nat.min (size inner) 100000 + 1) * Nat.min (max.getD (min + 1)) 1001 + 1

def sizes : List Node → Nat
  | [] => 0
  | n :: ns => size n + sizes ns

end

/-! ## The code of a pattern -/

mutual

/-- The number of instructions of a pattern. -/
def count : Node → Nat
  | .empty => 0
  | .chars _ | .test _ => 1
  | .seq items => counts items
  | .either options => countEither options
  | .group _ inner => count inner + 2
  | .rep inner min none _ => min * count inner + (count inner + 2)
  | .rep inner min (some max) _ => min * count inner + (max - min) * (count inner + 1)

def counts : List Node → Nat
  | [] => 0
  | n :: ns => count n + counts ns

def countEither : List Node → Nat
  | [] => 0
  | [n] => count n
  | n :: o :: ns => count n + 2 + countEither (o :: ns)

end

/-- The code of `n` copies, the first at the address `b`, given that of one. -/
def copies (c : Nat → List Op) (len : Nat) : Nat → Nat → List Op
  | _, 0 => []
  | b, n + 1 => c b ++ copies c len (b + len) n

/-- The code of `n` copies that each fork to `e`. -/
def forks (c : Nat → List Op) (len e : Nat) (greedy : Bool) : Nat → Nat → List Op
  | _, 0 => []
  | b, n + 1 => choice (b + 1) e greedy :: (c (b + 1) ++ forks c len e greedy (b + 1 + len) n)

mutual

/-- The instructions of a pattern, from the address `b` on. -/
def code : Node → Nat → List Op
  | .empty, _ => []
  | .chars rs, _ => [.cls rs]
  | .seq items, b => codeSeq items b
  | .either options, b => codeEither options (b + countEither options) b
  | .group index inner, b => .save (2 * index) :: (code inner (b + 1) ++ [.save (2 * index + 1)])
  | .rep inner min none greedy, b =>
    copies (code inner) (count inner) b min ++
      choice (b + min * count inner + 1) (b + min * count inner + (count inner + 2)) greedy ::
        (code inner (b + min * count inner + 1) ++ [.jump (b + min * count inner)])
  | .rep inner min (some max) greedy, b =>
    copies (code inner) (count inner) b min ++
      forks (code inner) (count inner)
        (b + min * count inner + (max - min) * (count inner + 1)) greedy
        (b + min * count inner) (max - min)
  | .test w, _ => [.assert w]

def codeSeq : List Node → Nat → List Op
  | [], _ => []
  | n :: ns, b => code n b ++ codeSeq ns (b + count n)

/-- The code of alternatives whose end is `e`. -/
def codeEither : List Node → Nat → Nat → List Op
  | [], _, _ => []
  | [n], _, b => code n b
  | n :: o :: ns, e, b =>
    .split (b + 1) (b + count n + 2) ::
      (code n (b + 1) ++ .jump e :: codeEither (o :: ns) e (b + count n + 2))

end

theorem length_copies {c : Nat → List Op} {len : Nat} (h : ∀ b, (c b).length = len) (b n : Nat) :
    (copies c len b n).length = n * len := by
  induction n generalizing b with
  | zero => simp [copies]
  | succ n ih => rw [copies, List.length_append, h, ih, Nat.succ_mul]; omega

theorem length_forks {c : Nat → List Op} {len : Nat} (h : ∀ b, (c b).length = len) (e : Nat)
    (greedy : Bool) (b n : Nat) : (forks c len e greedy b n).length = n * (len + 1) := by
  induction n generalizing b with
  | zero => simp [forks]
  | succ n ih =>
    rw [forks, List.length_cons, List.length_append, h, ih, Nat.succ_mul]; omega

mutual

theorem length_code : ∀ (n : Node) (b : Nat), (code n b).length = count n
  | .empty, _ | .chars _, _ | .test _, _ => by simp [code, count]
  | .seq items, b => by rw [code, count]; exact length_codeSeq items b
  | .either options, b => by rw [code, count]; exact length_codeEither options _ b
  | .group index inner, b => by
    simp only [code, count, List.length_cons, List.length_append, length_code inner,
      List.length_nil]
  | .rep inner min none greedy, b => by
    simp only [code, count, List.length_append, List.length_cons, length_code inner,
      length_copies (length_code inner), List.length_nil]
  | .rep inner min (some max) greedy, b => by
    simp only [code, count, List.length_append, length_copies (length_code inner),
      length_forks (length_code inner)]

theorem length_codeSeq : ∀ (ns : List Node) (b : Nat), (codeSeq ns b).length = counts ns
  | [], _ => rfl
  | n :: ns, b => by
    rw [codeSeq, counts, List.length_append, length_code n, length_codeSeq ns]

theorem length_codeEither : ∀ (ns : List Node) (e b : Nat),
    (codeEither ns e b).length = countEither ns
  | [], _, _ => rfl
  | [n], _, b => by rw [codeEither, countEither, length_code n]
  | n :: o :: ns, e, b => by
    rw [codeEither, countEither, List.length_cons, List.length_append, length_code n,
      List.length_cons, length_codeEither (o :: ns)]
    omega

end

/-! ## `emit` writes that code -/

theorem set_middle (p c : List Op) (x y : Op) : (p ++ x :: c).set p.length y = p ++ y :: c := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl

/-- What `f` appends is the code `c` from the program's end on. -/
def Emits (f : List Op → List Op) (c : Nat → List Op) : Prop := ∀ p, f p = p ++ c p.length

theorem times_eq {f : List Op → List Op} {c : Nat → List Op} {len : Nat} (hf : Emits f c)
    (h : ∀ b, (c b).length = len) (n : Nat) (p : List Op) :
    times f n p = p ++ copies c len p.length n := by
  induction n generalizing p with
  | zero => simp [times, copies]
  | succ n ih => rw [times, ih, hf, copies, List.length_append, h, List.append_assoc]

/-- The addresses of the forks that `optional` writes from `b` on. -/
def forkAt (len : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | b, n + 1 => b :: forkAt len (b + 1 + len) n

theorem optional_eq {f : List Op → List Op} {c : Nat → List Op} {len : Nat} (hf : Emits f c)
    (h : ∀ b, (c b).length = len) (n : Nat) (p : List Op) (fs : List Nat) :
    ∃ q, optional f n p fs = (p ++ q, fs ++ forkAt len p.length n) ∧
      q.length = n * (len + 1) ∧
      ∀ (pre : List Op) (e : Nat) (greedy : Bool), pre.length = p.length →
        (forkAt len p.length n).foldl (fun q f => q.set f (choice (f + 1) e greedy)) (pre ++ q) =
          pre ++ forks c len e greedy p.length n := by
  induction n generalizing p fs with
  | zero => exact ⟨[], by simp [optional, forkAt], by simp, fun pre e g _ => by simp [forkAt, forks]⟩
  | succ n ih =>
    have hl : (p ++ .split 0 0 :: c (p.length + 1)).length = p.length + 1 + len := by
      rw [List.length_append, List.length_cons, h]; omega
    obtain ⟨q, h1, h2, h3⟩ := ih (p ++ .split 0 0 :: c (p.length + 1)) (fs ++ [p.length])
    refine ⟨.split 0 0 :: (c (p.length + 1) ++ q), ?_, ?_, ?_⟩
    · rw [optional, hf, List.append_assoc, List.length_append]
      show optional f n (p ++ .split 0 0 :: c (p.length + 1)) _ = _
      rw [h1, forkAt, hl]; simp
    · rw [List.length_cons, List.length_append, h, h2, Nat.succ_mul]; omega
    · intro pre e greedy hp
      rw [hl] at h3
      rw [forkAt, List.foldl_cons, ← hp, set_middle, hp]
      have := h3 (pre ++ choice (p.length + 1) e greedy :: c (p.length + 1)) e greedy (by
        rw [List.length_append, List.length_cons, h, hp]; omega)
      rw [forks]
      simpa using this

mutual

theorem emit_eq : ∀ (n : Node), Emits (emit n) (code n)
  | .empty => fun p => by simp [emit, code]
  | .chars _ => fun p => by simp [emit, code]
  | .test _ => fun p => by simp [emit, code]
  | .seq items => fun p => by rw [emit, code]; exact emitSeq_eq items p
  | .either options => fun p => by
    obtain ⟨q, js, h1, h2, h3⟩ := emitEither_eq options p []
    rw [emit, h1]
    dsimp only
    rw [List.nil_append, List.length_append, h2, h3 p _ rfl, code]
  | .group index inner => fun p => by
    rw [emit, emit_eq inner, code, List.length_append]; simp
  | .rep inner min none greedy => fun p => by
    have hc := length_code inner
    rw [emit, times_eq (emit_eq inner) hc]
    have he : ∀ q : List Op, q ++ [Op.split 0 0] ++ code inner (q ++ [Op.split 0 0]).length ++
        [Op.jump q.length] =
          q ++ Op.split 0 0 :: (code inner (q.length + 1) ++ [Op.jump q.length]) :=
      fun q => by rw [List.length_append]; simp
    rw [emit_eq inner, he, set_middle]
    simp [code, hc, length_copies hc, Nat.add_assoc]
  | .rep inner min (some max) greedy => fun p => by
    have hc := length_code inner
    rw [emit, times_eq (emit_eq inner) hc]
    obtain ⟨q, h1, h2, h3⟩ := optional_eq (emit_eq inner) hc (max - min)
      (p ++ copies (code inner) (count inner) p.length min) []
    have hl : (p ++ copies (code inner) (count inner) p.length min).length =
        p.length + min * count inner := by rw [List.length_append, length_copies hc]
    rw [h1]
    dsimp only
    rw [List.nil_append, h3 _ _ _ rfl, code, List.length_append, h2, hl, List.append_assoc]

theorem emitSeq_eq : ∀ (ns : List Node), Emits (emitSeq ns) (codeSeq ns)
  | [] => fun p => by simp [emitSeq, codeSeq]
  | n :: ns => fun p => by
    rw [emitSeq, emit_eq n, emitSeq_eq ns, codeSeq, List.length_append, length_code n,
      List.append_assoc]

theorem emitEither_eq : ∀ (ns : List Node) (p : List Op) (js : List Nat),
    ∃ q ks, emitEither ns p js = (p ++ q, js ++ ks) ∧ q.length = countEither ns ∧
      ∀ (pre : List Op) (e : Nat), pre.length = p.length →
        ks.foldl (fun q j => q.set j (Op.jump e)) (pre ++ q) = pre ++ codeEither ns e p.length
  | [], p, js => ⟨[], [], by simp [emitEither], rfl, fun pre e _ => by simp [codeEither]⟩
  | [n], p, js => ⟨code n p.length, [], by rw [emitEither, emit_eq n]; simp,
      by rw [length_code n, countEither], fun pre e _ => by simp [codeEither]⟩
  | n :: o :: ns, p, js => by
    have hn := length_code n
    let head := Op.split (p.length + 1) (p.length + count n + 2) :: code n (p.length + 1)
    have hh : (p ++ head).length = p.length + count n + 1 := by
      simp only [head, List.length_append, List.length_cons, hn]; omega
    have hr : (p ++ (head ++ [Op.jump 0])).length = p.length + count n + 2 := by
      rw [← List.append_assoc, List.length_append, hh]; rfl
    obtain ⟨q, ks, h1, h2, h3⟩ := emitEither_eq (o :: ns) (p ++ (head ++ [.jump 0]))
      (js ++ [p.length + count n + 1])
    refine ⟨head ++ .jump 0 :: q, (p.length + count n + 1) :: ks, ?_, ?_, ?_⟩
    · have he : emit n (p ++ [.split 0 0]) = p ++ .split 0 0 :: code n (p.length + 1) := by
        rw [emit_eq n, List.length_append]; simp
      have hq : (p ++ .split 0 0 :: code n (p.length + 1)).length = p.length + count n + 1 := by
        rw [List.length_append, List.length_cons, hn]; omega
      rw [emitEither, he, hq, List.append_assoc]
      show emitEither _ (List.set (p ++ .split 0 0 :: (code n (p.length + 1) ++ [.jump 0])) _ _) _ = _
      rw [set_middle]
      show emitEither (o :: ns) (p ++ (head ++ [.jump 0])) _ = _
      rw [h1]; simp
    · have : head.length = count n + 1 := by simp only [head, List.length_cons, hn]
      rw [List.length_append, this, List.length_cons, h2, countEither]
      omega
    · intro pre e hp
      have hj : (pre ++ head).length = p.length + count n + 1 := by
        rw [← hh, List.length_append, List.length_append, hp]
      rw [List.foldl_cons, ← List.append_assoc, ← hj, set_middle]
      have := h3 (pre ++ head ++ [.jump e]) e (by
        rw [hr, List.length_append, hj]; rfl)
      rw [List.append_assoc] at this
      rw [show (pre ++ head) ++ .jump e :: q = (pre ++ head) ++ ([.jump e] ++ q) from rfl, this, hr,
        codeEither]
      simp [head]

end

/-! ## The size bounds the number of instructions -/

mutual

/-- Whether every quantifier has bounds of at most 1,000, in order, as `count` of the parser
requires. -/
def inBounds : Node → Bool
  | .empty | .chars _ | .test _ => true
  | .seq items => allInBounds items
  | .either options => allInBounds options
  | .group _ inner => inBounds inner
  | .rep inner min none _ => inBounds inner && decide (min ≤ 1000)
  | .rep inner min (some max) _ => inBounds inner && decide (min ≤ max) && decide (max ≤ 1000)

def allInBounds : List Node → Bool
  | [] => true
  | n :: ns => inBounds n && allInBounds ns

end

theorem rep_size {s k : Nat} (hs : (Nat.min s 100000 + 1) * Nat.min k 1001 + 1 ≤ 100000)
    (hk : 0 < k) (hk' : k ≤ 1001) :
    s ≤ 100000 ∧ (Nat.min s 100000 + 1) * Nat.min k 1001 = (s + 1) * k := by
  have h0 : Nat.min k 1001 = k := Nat.min_eq_left hk'
  rw [h0] at hs ⊢
  have h1 : Nat.min s 100000 + 1 ≤ (Nat.min s 100000 + 1) * k := Nat.le_mul_of_pos_right _ hk
  have h2 : s < 100000 := by
    rcases Nat.lt_or_ge s 100000 with h | h
    · exact h
    · have : Nat.min s 100000 = 100000 := Nat.min_eq_right h
      omega
  rw [show Nat.min s 100000 = s from Nat.min_eq_left (Nat.le_of_lt h2)]
  exact ⟨Nat.le_of_lt h2, rfl⟩

mutual

/-- A pattern whose size is at most 100,000 has at most as many instructions as its size. So
the program that `compile` gives has at most 100,003 (std.regex-syntax). -/
theorem count_le : ∀ (n : Node), inBounds n = true → size n ≤ 100000 → count n ≤ size n
  | .empty, _, _ | .chars _, _, _ | .test _, _, _ => by simp [count, size]
  | .seq items, h, hs => by
    rw [inBounds] at h; rw [size] at hs ⊢; rw [count]; exact counts_le items h hs
  | .either options, h, hs => by
    rw [inBounds] at h; rw [size] at hs ⊢; rw [count]
    have := countEither_le options h (by omega); omega
  | .group _ inner, h, hs => by
    rw [inBounds] at h; rw [size] at hs ⊢; rw [count]
    have := count_le inner h (by omega); omega
  | .rep inner min none _, h, hs => by
    simp only [inBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [size, Option.getD_none] at hs ⊢
    obtain ⟨h1, h2⟩ := rep_size hs (Nat.succ_pos _) (by omega)
    have h3 := count_le inner h.1 h1
    have h4 : (count inner + 1) * (min + 1) ≤ (size inner + 1) * (min + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [h2, count]
    rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_comm (count inner)] at h4
    omega
  | .rep inner min (some max) _, h, hs => by
    simp only [inBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [size, Option.getD_some] at hs ⊢
    rw [count]
    rcases Nat.eq_zero_or_pos max with rfl | hm
    · have : min = 0 := by omega
      subst this; simp
    obtain ⟨h1, h2⟩ := rep_size hs hm (by omega)
    have h3 := count_le inner h.1.1 h1
    have h4 : (count inner + 1) * max ≤ (size inner + 1) * max := Nat.mul_le_mul_right _ (by omega)
    have h5 : min * count inner ≤ min * (count inner + 1) := Nat.mul_le_mul_left _ (by omega)
    have h6 : min * (count inner + 1) + (max - min) * (count inner + 1) =
        (count inner + 1) * max := by
      rw [← Nat.add_mul, Nat.mul_comm]; congr 1; omega
    rw [h2]; omega

theorem counts_le : ∀ (ns : List Node), allInBounds ns = true → sizes ns ≤ 100000 →
    counts ns ≤ sizes ns
  | [], _, _ => Nat.le_refl _
  | n :: ns, h, hs => by
    simp only [allInBounds, Bool.and_eq_true] at h
    rw [sizes] at hs ⊢; rw [counts]
    have h1 := count_le n h.1 (by omega)
    have h2 := counts_le ns h.2 (by omega)
    omega

theorem countEither_le : ∀ (ns : List Node), allInBounds ns = true → sizes ns ≤ 100000 →
    countEither ns ≤ 2 * ns.length + sizes ns
  | [], _, _ => Nat.zero_le _
  | [n], h, hs => by
    simp only [allInBounds, Bool.and_eq_true] at h
    rw [sizes] at hs ⊢; rw [countEither]
    have := count_le n h.1 (by omega); omega
  | n :: o :: ns, h, hs => by
    rw [allInBounds, Bool.and_eq_true] at h
    rw [sizes] at hs ⊢; rw [countEither, List.length_cons]
    have h1 := count_le n h.1 (by omega)
    have h2 := countEither_le (o :: ns) h.2 (by omega)
    omega

end

end Stilt.Library.Regex
