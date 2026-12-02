import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LOCC.DetectorMoment

/-- The fourth-moment estimate used to turn product-detector leakage into
    an error bound, with arbitrary finite outcome weights. -/
theorem fourth_moment {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * x i)^4 ≤ ∑ i ∈ s, p i * (x i)^4 := by
  let m := ∑ i ∈ s, p i * x i
  have point (y : ℝ) : 4*m^3*y - 3*m^4 ≤ y^4 := by
    nlinarith [mul_nonneg (sq_nonneg (y-m))
      (add_nonneg (sq_nonneg (y+m)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg m))),
      show (y-m)^2*((y+m)^2+2*m^2) = y^4-4*m^3*y+3*m^4 by ring]
  have h := Finset.sum_le_sum (s := s) (fun i hi => mul_le_mul_of_nonneg_left (point (x i)) (hp i hi))
  have identity (i : ι) : p i*(4*m^3*x i-3*m^4) =
      4*m^3*(p i*x i)-3*m^4*p i := by ring
  simp_rw [identity] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ht] at h
  change m^4 ≤ _
  change 4*m^3*m - 3*m^4*1 ≤ _ at h
  linarith only [h, show 4*m^3*m-3*m^4*1=m^4 by ring]

#print axioms fourth_moment

end LOCC.DetectorMoment
