import Lean

namespace DegreeBackdoor

/-- Splitting a direction into two steps, with the second based at the
intermediate point. Holds also after taking the other differences. -/
theorem telescope (f0 f1 f2 : Bool) :
    (f0 ^^ f2) = ((f0 ^^ f1) ^^ (f1 ^^ f2)) := by
  cases f0 <;> cases f1 <;> cases f2 <;> decide

/-- At most half of the scaled mass of a compatible leaf survives,
when at least one independently sampled queried bit must match. -/
theorem compatible (fixedBits : Nat) (hit : 1 ≤ fixedBits) :
    2 ≤ 2^fixedBits := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hit
  simpa using h

/-- Integer version of the implication used to count lightly pinned groups. -/
theorem goodGroups (total bad : Nat) (hb : 2*bad ≤ total) :
    total ≤ 2*(total-bad) := by omega

/-- Conditional sign prediction lower bound: when p≥1/2 and p≤u,
u(1-p)≥p(1-u). Scaled by a common positive denominator. -/
theorem leafRisk (p u den : Nat) (le : p ≤ u) :
    p*(den-u) ≤ u*(den-p) := by
  have h := Nat.mul_le_mul_right den le
  have hp := Nat.mul_sub p den u
  have hu := Nat.mul_sub u den p
  rw [Nat.mul_comm u p] at hu
  omega

end DegreeBackdoor
