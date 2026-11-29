import PuncturedDeBruijn
import SkewRun

example : ∀ n : Nat, 1 ≤ n → n ≤ 3 → ∀ s : Golomb.Sequence n,
    Golomb.punctured n s = true → Golomb.ideal n s = true →
    Golomb.hasRecurrence n s = true := by
  intro n positive small
  exact Golomb.spanN_up_to_three n positive small

#print axioms Golomb.spanN_up_to_three

example (m : Nat) (cycle : Golomb.Sequence (m + 1)) :
    Golomb.ideal (m + 1) cycle = true ↔
      ∀ shift : Nat, 0 < shift → shift < 2^(m + 1) - 1 →
        Golomb.hammingDistance (m + 1) cycle shift = 2^m :=
  Golomb.ideal_iff_distance m cycle

#print axioms Golomb.ideal_iff_distance

example (bit : Int → Bool) (width period : Int)
    (long : 4 ≤ width) (fits : width ≤ period)
    (periodic : ∀ t m : Int, bit (t + m * period) = bit t)
    (skew : ∀ t : Int, -period < t → t < period → t ≠ 0 → bit (-t) = !bit t)
    (different : bit 1 ≠ bit 3)
    (avoidsZero : ¬ Golomb.Run bit false width) :
    ¬ Golomb.Run bit true width := by
  intro allOnes
  exact avoidsZero (Golomb.skew_run_obstruction bit width period
    long fits periodic skew different allOnes)

#print axioms Golomb.skew_run_obstruction
