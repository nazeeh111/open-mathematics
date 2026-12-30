import PairedCycles

/-! Fresh consumer of the compiled modules. -/
open PairedCycles

example (w : Word) : ∃ tour, check 5 tour = true ∧ Agrees w tour :=
  (five w).2

example (w : Word) (h : AtMostOne 7 w) :
    ∃ tour, check 7 tour = true ∧ Agrees w tour :=
  (seven w h).2

example : UniformFan 7 (fun _ _ _ _ => true) :=
  (seven (fun _ _ _ _ => true) (fun _ _ _ _ _ _ _ _ _ _ =>
    show changes true true true true true ≤ 1 from by decide)).1

/-- Negative tests change one feature at a time in a valid five-site cycle. -/
private def trial (endMark : Nat) (sign : Bool) : List Cell :=
  [A 1 3 4 endMark, B 0 3 4 5, A 0 1 4 1, B 0 1 2 2,
   A 1 2 3 3, B 0 2 3 0, R 0 1 2 3 sign, R 0 1 3 4 false]

set_option maxHeartbeats 8000000

example : check 5 (trial 4 false) = true := by decide +kernel
example : check 5 (trial 3 false) = false := by decide +kernel
example : check 5 (trial 4 true) = false := by decide +kernel
example : check 5 ((trial 4 false).drop 1) = false := by decide +kernel
example : shape 7 ⟨0,1,2,3,true,0⟩ = false := by decide +kernel
example : changes true false true true true = 2 := by decide +kernel

#print axioms PairedCycles.packet_iff
#print axioms PairedCycles.fan5
#print axioms PairedCycles.fan7
#print axioms PairedCycles.realize5
#print axioms PairedCycles.realize7
#print axioms PairedCycles.five_or_seven
