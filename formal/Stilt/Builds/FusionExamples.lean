import Stilt.Builds.SameMeaning

/-!
# What each condition of fusion is for

A pair of loops that the rules accept, and for each condition of `Loops.Legal` and `Fuses` a pair
that breaks it and ends otherwise once it is one loop.
-/

namespace Stilt

namespace Builds

namespace FusionExamples

/-- `a * 2`, which a check stops past 2^62. -/
def twice : Prim where
  eval ns := if ns.getD 0 0 < 4611686018427387904 then .ok (ns.getD 0 0 * 2) else .error .overflow
  total := false
  sound h := by cases h

/-- `a / b`, which a check stops for a `b` of 0. -/
def over : Prim where
  eval ns := if ns.getD 1 0 = 0 then .error .divide else .ok (ns.getD 0 0 / ns.getD 1 0)
  total := false
  sound h := by cases h

/-- `d = a`. -/
def is (d : Var) (n : Int64) : Code := .stmt (.set d (.num n))

/-- `d = a + b`, wrapping. -/
def plus (d : Var) (a b : Atom) : Code := .stmt (.prim d add [a, b] .proved)

/-- Appends what `x` holds to the list. -/
def emit (x : Var) : Code := .stmt (.push 0 [] (.copy x) .proved 0)

/-- The loops of these examples. The list is 0, its element 1, its index, length and test 2 to 4;
the producer counts 5 up to 6, with its test in 7. -/
def loops (make setup body : Code) : Loops :=
  { l := 0, y := 1, i := 2, n := 3, t := 4, kp := 0, kn := 1, kc := 2, make, setup, body }

/-- A producer's turn that counts, and runs `c`. -/
def upTo (c : Code) : Code := counted 5 6 7 0 c

/-- How a program over values ends, and what it shows. -/
def ending (c : Code) : End × List Int64 :=
  let o := ByValue.machine.run [] 9 c (.start [])
  (o.how, o.state.world.out)

/-- `start`, then the two loops, or the one, then `rest`. -/
def both (p : Loops) (start rest : Code) : (End × List Int64) × (End × List Int64) :=
  (ending (start ;; p.before ;; rest), ending (start ;; p.after ;; rest))

/-! ## A pair that the rules accept -/

/-- `for i in 0..4 { out.push(i + 10) }`, then `for y in out { s = s + y }`. -/
def sum : Loops :=
  loops (upTo (plus 8 (.var 5) (.num 10) ;; emit 8)) (is 9 0) (plus 9 (.var 9) (.var 1))

theorem sum_legal : sum.Legal where
  plain := by simp [sum, loops, upTo, counted, plus, emit, is, Code.Flat, Stmt.effect]
  exits := by decide
  labels := by decide
  own := ⟨by decide, by decide, by decide⟩
  list := by decide
  apart := by decide
  between := by decide
  setup := by decide
  once := by decide
  ends _ := counted_ends (by simp [plus, emit, Code.Flat, Stmt.effect]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  trusts h := absurd h (by decide)

example : both sum (is 6 4) (.stmt (.print (.var 9))) = ((.next, [46]), (.next, [46])) := by decide

/-- In a loop around the two, which prints the sum in each turn: the list and its index may differ
from turn to turn, and nothing reads them. -/
theorem sum_in_a_loop (N : Nat → Nat) : Fuses N [] (fun _ => sum.lost)
    (.loop (is 5 0 ;; sum.before ;; .stmt (.print (.var 9))))
    (.loop (is 5 0 ;; sum.after ;; .stmt (.print (.var 9)))) sum.lost :=
  .weaken (D₁ := sum.lost) (D₁' := sum.lost) (by simp) (fun _ => id)
    (.loop (.seq (D₁ := sum.lost) (.stmt (by decide) (by decide))
      (.seq (D₁ := sum.lost ++ sum.lost) (.loops sum_legal (by decide) (by decide))
        (.stmt (by decide) (by decide)))))

/-! ## No effect, and no panic between the two -/

example : both (loops (upTo (emit 5 ;; .stmt (.print (.var 5)))) .skip (.stmt (.print (.var 1))))
    (is 6 2) .skip = ((.next, [0, 1, 0, 1]), (.next, [0, 0, 1, 1])) := by decide

example : both (loops (.stmt (.panic 1)) (.stmt (.panic 2)) .skip) .skip .skip =
    ((.panic 1 .user, []), (.panic 2 .user, [])) := by decide

/-! ## At most one of the two can panic -/

/-- The producer panics on its third element, and the consumer on its first. -/
def panics : Loops :=
  loops (upTo (.stmt (.prim 8 over [.num 1, .var 10] (.checked 1)) ;; emit 8 ;;
    plus 10 (.var 10) (.num (-1)))) .skip (.stmt (.panic 2))

example : both panics (is 6 4 ;; is 10 2) .skip =
    ((.panic 1 .divide, []), (.panic 2 .user, [])) := by decide

/-! ## A consumer that can stop early -/

/-- `any`: the consumer leaves at its first element. The producer counts what it did in 10. -/
def any (make : Code) : Loops := loops (upTo (emit 5 ;; make)) .skip (.br 2)

/-- The producer's panic would be skipped. -/
example : both (any (.stmt (.panic 1))) (is 6 4) .skip =
    ((.panic 1 .user, []), (.next, [])) := by decide

/-- What the producer computed is short when code after the loops reads it. -/
example : both (any (plus 10 (.var 10) (.num 1))) (is 6 4) (.stmt (.print (.var 10))) =
    ((.next, [4]), (.next, [0])) := by decide

/-- So it is when the next turn of a loop around the two reads it. -/
def twiceOver (pair : Code) : Code :=
  is 12 2 ;; .block 9 (.loop (counted 11 12 13 9
    (.stmt (.print (.var 10)) ;; is 5 0 ;; is 6 2 ;; pair)))

example : ending (twiceOver (any (plus 10 (.var 10) (.num 1))).before) = (.next, [0, 2]) ∧
    ending (twiceOver (any (plus 10 (.var 10) (.num 1))).after) = (.next, [0, 0]) := by decide

/-! ## A producer that may never end -/

/-- It appends once and turns forever: the consumer's panic is never reached. -/
def forever : Loops := loops (.ite (.var 10) .skip (emit 5 ;; is 10 1)) .skip (.stmt (.panic 2))

example : both forever .skip .skip = ((.more, []), (.panic 2 .user, [])) := by decide

/-! ## Code that goes without a check, by a proof that rests on the producer's end -/

/-- `loop { if first { out.push(i) }; i = i * 2; if k > 0 { break } }`: past it, `k` is positive.
With a `k` of 0 it panics. -/
def waits : Code :=
  .ite (.var 9) .skip (emit 8 ;; is 9 1) ;; .stmt (.prim 8 twice [.var 8] (.checked 1)) ;;
    .ite (.var 10) (.br 0) .skip

/-- The division by `k`, whose check a proof dropped, in the consumer, then in the code between. -/
def divides : Code := .stmt (.prim 11 over [.num 100, .var 10] .proved)

/-- `i` starts high, so that its overflow comes after a few turns. -/
example : both (loops waits .skip divides) (is 8 1152921504606846976) .skip =
    ((.panic 1 .overflow, []), (.fault, [])) := by decide

example : both (loops waits divides .skip) (is 8 1152921504606846976) .skip =
    ((.panic 1 .overflow, []), (.fault, [])) := by decide

/-! ## Loops that share variables -/

/-- The consumer reads what the producer sets. -/
example : both (loops (upTo (emit 5)) .skip (.stmt (.set 9 (.copy 5)))) (is 6 4)
    (.stmt (.print (.var 9))) = ((.next, [4]), (.next, [3])) := by decide

/-- The producer reads what the consumer sets. -/
example : both (loops (upTo (plus 8 (.var 9) (.num 1) ;; emit 8)) .skip
      (.stmt (.set 9 (.copy 1)))) (is 6 3) (.stmt (.print (.var 9))) =
    ((.next, [1]), (.next, [3])) := by decide

/-- The producer appends what the consumer sets, and reads it nowhere else. -/
example : both (loops (upTo (emit 9)) .skip (plus 9 (.var 1) (.num 1))) (is 6 3)
    (.stmt (.print (.var 9))) = ((.next, [1]), (.next, [3])) := by decide

/-- The code between reads what the producer sets. -/
example : both (loops (upTo (emit 5)) (.stmt (.set 9 (.copy 5))) .skip) (is 6 4)
    (.stmt (.print (.var 9))) = ((.next, [4]), (.next, [0])) := by decide

/-! ## A list that something else reads, or that is made once -/

/-- Code after the loops reads the list. -/
example : both (loops (upTo (emit 5)) .skip .skip) (is 6 4)
    (.stmt (.len 9 0 [] .proved) ;; .stmt (.print (.var 9))) =
    ((.next, [4]), (.next, [0])) := by decide

/-- A list made once, before a loop around the two: in the second turn, the consumer goes over what
both turns appended. -/
def addUp : Loops := loops (upTo (emit 5)) .skip (plus 9 (.var 9) (.var 1))

/-- `pair` twice, then prints what it summed. -/
def summedTwice (pair : Code) : Code :=
  is 12 2 ;; .block 9 (.loop (counted 11 12 13 9 (is 5 0 ;; is 6 2 ;; pair))) ;;
    .stmt (.print (.var 9))

example : ending (.stmt (.new 0) ;; summedTwice (addUp.producer ;; addUp.setup ;; addUp.consumer)) =
      (.next, [3]) ∧ ending (summedTwice addUp.after) = (.next, [2]) := by decide

end FusionExamples

end Builds

end Stilt
