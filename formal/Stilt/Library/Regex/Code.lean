import Stilt.Library.Regex.Program

/-!
# The code of a pattern

`code` gives the instructions of a pattern from its parts, with each address already known, and
`emit_eq` says that `emit`, which fills in the addresses of a quantifier's end at the end,
writes them.
-/

namespace Stilt.Library.Regex

/-- The number of instructions of a repetition of a part that has `len`. -/
def width (ends : Bool) (len : Nat) : Nat := if ends then len + 2 else len

/-- The number of instructions of the first `n` repetitions, the last of `w`. -/
def required (len w : Nat) : Nat → Nat
  | 0 => 0
  | 1 => w
  | n + 2 => len + required len w (n + 1)

/-- The number of instructions of a quantifier whose part has `len`. -/
def countRep (ends : Bool) (len min : Nat) (max : Option Nat) : Nat :=
  required len (width ends len) min + match max with
    | none => width ends len + 2
    | some max => (max - min) * (width ends len + 1)

mutual

/-- The number of instructions of a pattern. -/
def count : Node → Nat
  | .empty => 0
  | .chars _ | .test _ => 1
  | .seq items => counts items
  | .either options => countEither options
  | .group _ inner => count inner + 2
  | .rep inner min max _ => countRep (marks inner min max) (count inner) min max

def counts : List Node → Nat
  | [] => 0
  | n :: ns => count n + counts ns

def countEither : List Node → Nat
  | [] => 0
  | [n] => count n
  | n :: o :: ns => count n + 2 + countEither (o :: ns)

end

/-- The code of one repetition at the address `b`, given that of its part. One that matched
nothing goes to `stop` when it `ends` the quantifier. -/
def once (ends : Bool) (c : Nat → List Op) (stop b : Nat) : List Op :=
  if ends then .enter :: (c (b + 1) ++ [.leave stop]) else c b

/-- The code of the first `n` repetitions, of which the last may end the quantifier. -/
def copies (ends : Bool) (c : Nat → List Op) (len stop : Nat) : Nat → Nat → List Op
  | _, 0 => []
  | b, 1 => once ends c stop b
  | b, n + 2 => c b ++ copies ends c len stop (b + len) (n + 1)

/-- The code of `n` repetitions that each fork to `stop`. -/
def forks (ends : Bool) (c : Nat → List Op) (len stop : Nat) (greedy : Bool) : Nat → Nat → List Op
  | _, 0 => []
  | b, n + 1 => choice (b + 1) stop greedy ::
      (once ends c stop (b + 1) ++ forks ends c len stop greedy (b + 1 + width ends len) n)

/-- The code of a loop at the address `b`. -/
def cycle (ends : Bool) (c : Nat → List Op) (stop : Nat) (greedy : Bool) (b : Nat) : List Op :=
  choice (b + 1) stop greedy :: (once ends c stop (b + 1) ++ [.jump b])

/-- The code of a quantifier at the address `b`, given that of its part. -/
def codeRep (ends : Bool) (c : Nat → List Op) (len min : Nat) (max : Option Nat) (greedy : Bool)
    (b : Nat) : List Op :=
  let stop := b + countRep ends len min max
  let top := b + required len (width ends len) min
  copies ends c len stop b min ++ match max with
    | none => cycle ends c stop greedy top
    | some max => forks ends c len stop greedy top (max - min)

mutual

/-- The instructions of a pattern, from the address `b` on. -/
def code : Node → Nat → List Op
  | .empty, _ => []
  | .chars rs, _ => [.cls rs]
  | .seq items, b => codeSeq items b
  | .either options, b => codeEither options (b + countEither options) b
  | .group index inner, b => .save (2 * index) :: (code inner (b + 1) ++ [.save (2 * index + 1)])
  | .rep inner min max greedy, b =>
    codeRep (marks inner min max) (code inner) (count inner) min max greedy b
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

section
variable {ends : Bool} {c : Nat → List Op} {len stop : Nat}

theorem length_once (h : ∀ b, (c b).length = len) (b : Nat) :
    (once ends c stop b).length = width ends len := by
  cases ends with
  | true => simp [once, width, h]
  | false => exact h b

theorem length_copies (h : ∀ b, (c b).length = len) (b n : Nat) :
    (copies ends c len stop b n).length = required len (width ends len) n := by
  fun_induction copies ends c len stop b n with
  | case1 => rfl
  | case2 b => exact length_once h b
  | case3 b n ih => rw [List.length_append, h, ih, required]

theorem length_forks (h : ∀ b, (c b).length = len) (greedy : Bool) (b n : Nat) :
    (forks ends c len stop greedy b n).length = n * (width ends len + 1) := by
  induction n generalizing b with
  | zero => simp [forks]
  | succ n ih =>
    rw [forks, List.length_cons, List.length_append, length_once h, ih, Nat.succ_mul]; omega

theorem length_codeRep (h : ∀ b, (c b).length = len) (min : Nat) (max : Option Nat) (greedy : Bool)
    (b : Nat) : (codeRep ends c len min max greedy b).length = countRep ends len min max := by
  unfold codeRep countRep
  dsimp only
  rw [List.length_append, length_copies h]
  cases max with
  | none => simp [cycle, length_once h]
  | some max => dsimp only; rw [length_forks h]

end

mutual

theorem length_code : ∀ (n : Node) (b : Nat), (code n b).length = count n
  | .empty, _ | .chars _, _ | .test _, _ => by simp [code, count]
  | .seq items, b => by rw [code, count]; exact length_codeSeq items b
  | .either options, b => by rw [code, count]; exact length_codeEither options _ b
  | .group index inner, b => by
    simp only [code, count, List.length_cons, List.length_append, length_code inner,
      List.length_nil]
  | .rep inner min max greedy, b => by
    rw [code, count]; exact length_codeRep (length_code inner) min max greedy b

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

/-- What `f` appends to an open program is `c b stop` once its open addresses are filled, where `b`
is the program's end and `stop` that of the quantifier. -/
def Opens (f : Open → Open) (greedy : Bool) (c : Nat → Nat → List Op) : Prop :=
  ∀ st, ∃ q js, f st = (st.1 ++ q, st.2 ++ js) ∧ (∀ stop, (c st.1.length stop).length = q.length) ∧
    ∀ stop pre suf, pre.length = st.1.length →
      js.foldl (fill stop greedy) (pre ++ (q ++ suf)) = pre ++ (c st.1.length stop ++ suf)

theorem Opens.none {greedy : Bool} : Opens (fun st => st) greedy fun _ _ => [] :=
  fun st => ⟨[], [], by simp, by simp, fun _ _ _ _ => rfl⟩

theorem Opens.then {f g : Open → Open} {greedy : Bool} {c d : Nat → Nat → List Op} {len : Nat}
    (hf : Opens f greedy c) (hl : ∀ b stop, (c b stop).length = len) (hg : Opens g greedy d) :
    Opens (fun st => g (f st)) greedy fun b stop => c b stop ++ d (b + len) stop := by
  intro st
  obtain ⟨q, js, h1, h2, h3⟩ := hf st
  obtain ⟨q', js', h4, h5, h6⟩ := hg (f st)
  have hq : (st.1 ++ q).length = st.1.length + len := by
    rw [List.length_append, ← h2 0, hl]
  rw [h1] at h4 h5 h6
  dsimp only at h4 h5 h6
  rw [hq] at h5 h6
  refine ⟨q ++ q', js ++ js', ?_, fun stop => ?_, fun stop pre suf hp => ?_⟩
  · show g (f st) = _
    rw [h1, h4]; simp
  · show (c st.1.length stop ++ d (st.1.length + len) stop).length = _
    rw [List.length_append, List.length_append, h2, h5]
  · show _ = pre ++ (c st.1.length stop ++ d (st.1.length + len) stop ++ suf)
    rw [List.foldl_append, List.append_assoc q q' suf, h3 stop pre _ hp, ← List.append_assoc pre,
      h6 stop _ suf (by rw [List.length_append, hl, hp])]
    simp

theorem Opens.code {f : List Op → List Op} {c : Nat → List Op} (hf : Emits f c) {greedy : Bool} :
    Opens (fun st => (f st.1, st.2)) greedy fun b _ => c b :=
  fun st => ⟨c st.1.length, [], by simp [hf st.1], fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem Opens.fork {greedy : Bool} :
    Opens emitFork greedy fun b stop => [choice (b + 1) stop greedy] :=
  fun st => ⟨[.split 0 0], [(st.1.length, true)], rfl, fun _ => rfl, fun stop pre suf hp => by
    show (pre ++ .split 0 0 :: suf).set st.1.length _ = _
    rw [← hp, set_middle]; rfl⟩

theorem Opens.leave {greedy : Bool} :
    Opens (fun st => (st.1 ++ [.leave 0], st.2 ++ [(st.1.length, false)])) greedy
      fun _ stop => [.leave stop] :=
  fun st => ⟨[.leave 0], [(st.1.length, false)], rfl, fun _ => rfl, fun stop pre suf hp => by
    show (pre ++ .leave 0 :: suf).set st.1.length _ = _
    rw [← hp, set_middle]; rfl⟩

section
variable {f : List Op → List Op} {c : Nat → List Op} {len : Nat} {greedy : Bool}

theorem opens_once (hf : Emits f c) (h : ∀ b, (c b).length = len) (ends : Bool) :
    Opens (emitOnce f ends) greedy fun b stop => once ends c stop b := by
  cases ends with
  | false => exact .code hf
  | true =>
    have h1 : Opens (fun st : Open => (st.1 ++ [.enter], st.2)) greedy fun _ _ => [.enter] :=
      Opens.code (f := (· ++ [.enter])) (c := fun _ => [.enter]) fun _ => rfl
    have h2 := (h1.then (len := 1) (fun _ _ => rfl) (.code hf)).then (len := 1 + len)
      (fun b _ => by rw [List.length_append, h]; rfl) .leave
    intro st
    obtain ⟨q, js, h3, h4, h5⟩ := h2 st
    exact ⟨q, js, h3, fun stop => by rw [← h4 stop]; simp [once],
      fun stop pre suf hp => by rw [h5 stop pre suf hp]; simp [once]⟩

theorem opens_required (hf : Emits f c) (h : ∀ b, (c b).length = len) (ends : Bool) (n : Nat) :
    Opens (emitRequired f ends n) greedy fun b stop => copies ends c len stop b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact .none
    | 1 => exact opens_once hf h ends
    | n + 2 => exact (opens_once hf h false).then (fun b _ => h b) (ih (n + 1) (by omega))

theorem opens_forks (hf : Emits f c) (h : ∀ b, (c b).length = len) (ends : Bool) (n : Nat) :
    Opens (emitForks f ends n) greedy fun b stop => forks ends c len stop greedy b n := by
  induction n with
  | zero => exact .none
  | succ n ih =>
    have h1 := (Opens.fork (greedy := greedy)).then (len := 1) (fun _ _ => rfl) (opens_once hf h ends)
    have h2 := h1.then (len := 1 + width ends len) (fun b stop => by rw [List.length_append, length_once h]; rfl) ih
    intro st
    obtain ⟨q, js, h3, h4, h5⟩ := h2 st
    have he : ∀ b stop, forks ends c len stop greedy b (n + 1) =
        [choice (b + 1) stop greedy] ++ once ends c stop (b + 1) ++
          forks ends c len stop greedy (b + (1 + width ends len)) n := fun b stop => by
      rw [forks, ← Nat.add_assoc]; simp
    refine ⟨q, js, h3, fun stop => ?_, fun stop pre suf hp => ?_⟩
    · show (forks ends c len stop greedy st.1.length (n + 1)).length = _
      rw [he]; exact h4 stop
    · show _ = pre ++ (forks ends c len stop greedy st.1.length (n + 1) ++ suf)
      rw [he]; exact h5 stop pre suf hp

theorem opens_cycle (hf : Emits f c) (h : ∀ b, (c b).length = len) (ends : Bool) (top : Nat) :
    Opens (fun st => let r := emitOnce f ends (emitFork st); (r.1 ++ [Op.jump top], r.2)) greedy
      fun b stop => choice (b + 1) stop greedy :: (once ends c stop (b + 1) ++ [.jump top]) := by
  have h1 := (Opens.fork (greedy := greedy)).then (len := 1) (fun _ _ => rfl) (opens_once hf h ends)
  have h2 : Opens (fun st : Open => (st.1 ++ [.jump top], st.2)) greedy fun _ _ => [.jump top] :=
    Opens.code (f := (· ++ [.jump top])) (c := fun _ => [.jump top]) fun _ => rfl
  have h3 := h1.then (len := 1 + width ends len) (fun b stop => by rw [List.length_append, length_once h]; rfl) h2
  intro st
  obtain ⟨q, js, h4, h5, h6⟩ := h3 st
  exact ⟨q, js, h4, fun stop => by rw [← h5 stop]; simp,
    fun stop pre suf hp => by rw [h6 stop pre suf hp]; simp⟩

theorem emitRepeated_eq (hf : Emits f c) (h : ∀ b, (c b).length = len) (ends : Bool) (min : Nat)
    (max : Option Nat) (greedy : Bool) :
    Emits (emitRepeated f ends min max greedy) (codeRep ends c len min max greedy) := by
  intro p
  have key : ∀ {g : Open → Open} {d : Nat → Nat → List Op}, Opens g greedy d →
      (g (p, [])).2.foldl (fill (g (p, [])).1.length greedy) (g (p, [])).1 =
        p ++ d p.length (p.length + (d p.length 0).length) := by
    intro g d hg
    obtain ⟨q, js, h1, h2, h3⟩ := hg (p, [])
    have := h3 (p ++ q).length p [] rfl
    rw [h1]
    simp only [List.append_nil, List.nil_append] at this ⊢
    rw [this, List.length_append, h2]
  have h1 := opens_required (greedy := greedy) hf h ends min
  unfold emitRepeated codeRep
  dsimp only
  cases max with
  | none =>
    obtain ⟨q, js, e1, e2, -⟩ := h1 (p, [])
    have hl : (emitRequired f ends min (p, [])).1.length =
        p.length + required len (width ends len) min := by
      rw [e1, List.length_append, ← e2 0, length_copies h]
    have h2 := h1.then (fun b stop => length_copies h b min)
      (opens_cycle hf h ends (p.length + required len (width ends len) min))
    have := key h2
    dsimp only at this ⊢
    rw [hl, this]
    simp [cycle, length_copies h, length_once h, countRep]
  | some max =>
    have := key (h1.then (fun b stop => length_copies h b min) (opens_forks hf h ends (max - min)))
    dsimp only at this ⊢
    rw [this]
    simp [length_copies h, length_forks h, countRep]

end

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
  | .rep inner min max greedy => fun p => by
    rw [emit, code]; exact emitRepeated_eq (emit_eq inner) (length_code inner) _ min max greedy p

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

end Stilt.Library.Regex
