import Lean

namespace Golomb

/-- An interval of consecutive equal bits in the integer lift of a sequence. -/
def Run (bit : Int → Bool) (value : Bool) (width : Int) : Prop :=
  ∃ start : Int, ∀ t : Int, start ≤ t → t < start + width → bit t = value

private theorem skew_interval (bit : Int → Bool) (width start : Int)
    (long : 4 ≤ width)
    (skew : ∀ t : Int, start ≤ t → t < start + width → t ≠ 0 → bit (-t) = !bit t)
    (different : bit 1 ≠ bit 3)
    (ones : ∀ t : Int, start ≤ t → t < start + width → bit t = true) :
    Run bit false width := by
  by_cases center : start ≤ 0 ∧ 0 < start + width
  · by_cases left : start = 0
    · have one := ones 1 (by omega) (by omega)
      have three := ones 3 (by omega) (by omega)
      exact False.elim (different (one.trans three.symm))
    · by_cases right : start + width = 1
      · have one := ones (-1) (by omega) (by omega)
        have three := ones (-3) (by omega) (by omega)
        have reflectOne := skew (-1) (by omega) (by omega) (by decide)
        have reflectThree := skew (-3) (by omega) (by omega) (by decide)
        rw [one] at reflectOne
        rw [three] at reflectThree
        exact False.elim (different (reflectOne.trans reflectThree.symm))
      · have one := ones 1 (by omega) (by omega)
        have negOne := ones (-1) (by omega) (by omega)
        have reflected := skew 1 (by omega) (by omega) (by decide)
        rw [one, negOne] at reflected
        contradiction
  · refine ⟨1 - (start + width), ?_⟩
    intro t lower upper
    have inRun := ones (-t) (by omega) (by omega)
    have reflected := skew (-t) (by omega) (by omega) (by omega)
    simpa [inRun] using reflected

/-- The Paley run obstruction for any skew periodic binary sequence whose
bits at positions 1 and 3 differ. -/
theorem skew_run_obstruction (bit : Int → Bool) (width period : Int)
    (long : 4 ≤ width) (fits : width ≤ period)
    (periodic : ∀ t m : Int, bit (t + m * period) = bit t)
    (skew : ∀ t : Int, -period < t → t < period → t ≠ 0 → bit (-t) = !bit t)
    (different : bit 1 ≠ bit 3) (allOnes : Run bit true width) :
    Run bit false width := by
  obtain ⟨origin, ones⟩ := allOnes
  have periodPositive : 0 < period := by omega
  let remainder := origin % period
  let quotient := origin / period
  have lower : 0 ≤ remainder := Int.emod_nonneg origin (by omega)
  have upper : remainder < period := Int.emod_lt_of_pos origin periodPositive
  have originEq : origin = remainder + quotient * period := by
    simpa [remainder, quotient, Int.mul_comm] using (Int.emod_add_ediv origin period).symm
  have normalized (start multiplier : Int)
      (originShift : origin = start + multiplier * period)
      (left : -period < start) (right : start + width ≤ period) :
      Run bit false width := by
    apply skew_interval bit width start long
    · intro t a b nonzero
      exact skew t (by omega) (by omega) nonzero
    · exact different
    · intro t a b
      rw [← periodic t multiplier]
      exact ones (t + multiplier * period) (by omega) (by omega)
  by_cases fitsRight : remainder + width ≤ period
  · exact normalized remainder quotient originEq (by omega) fitsRight
  · apply normalized (remainder - period) (quotient + 1)
    · rw [Int.add_mul]
      omega
    · omega
    · omega


end Golomb
