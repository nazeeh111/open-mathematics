import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branching on neighboring initial swaps

The variables A, B, C are the positive first terms of the exclusion
estimates. The nonnegative x, y, z are the truncated ratios. These
are real-variable implications, separate from the derivation of
the branch losses and the exponential estimates in the paper.
-/

namespace IrvingLeather.Neighbor
open Finset
set_option maxHeartbeats 900000

/-- The inequalities from the two possible exclusion orders. -/
theorem pair_product (r A B x y : ℝ) (hr : 0 ≤ r) (ha : 0 < A) (hy : 0 ≤ y)
    (ab : r*B*y < A) (ba : r*A*x < B) : r^2*x*y < 1 := by
  apply lt_of_mul_lt_mul_left _ ha.le
  calc
    A * (r^2*x*y) = r * (r*A*x) * y := by ring
    _ ≤ r * B * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ba.le hr) hy
    _ < A * 1 := by simpa using ab

/-- The two orders starting from the center plus the two
endpoint-to-center inequalities. -/
theorem triple_product (r A B C x y z m : ℝ)
    (hr : 0 ≤ r) (hb : 0 < B) (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (ab : r*B*y < A) (cb : r*B*y < C)
    (bac : r*A*x + r^2*C*z < B) (bca : r*C*z + r^2*A*x < B)
    (midpoint : 2*m ≤ x+z) : r^2*(1+r)*y*m < 1 := by
  have h₁ := mul_le_mul_of_nonneg_right ab.le hx
  have h₂ := mul_le_mul_of_nonneg_right cb.le hz
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show 0 ≤ r+r^2 from add_nonneg hr (sq_nonneg _))
  have aux : 0 ≤ B*(r^2*(1+r)*y) :=
    mul_nonneg hb.le (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hy)
  have h₄ := mul_le_mul_of_nonneg_left midpoint aux
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [h₃,h₄,bac,bca]

/-- Symmetrization at fixed product. The variables are exp(u),
exp(v), their geometric mean, the test constant, and exp(-D). -/
theorem product_threshold (X Y S c d : ℝ)
    (hs : 1 < S) (hc : 0 < c) (le : c ≤ 1) (hcd : c*d ≤ 1)
    (hxy : X*Y = S^2) (ham : 2*S ≤ X+Y)
    (test : c^2*(1-d*X)*(1-d*Y) < (X-1)*(Y-1)) :
    1+c < S*(1+c*d) := by
  have hd : c^2*d ≤ 1 := by
    linarith only [le,mul_le_mul_of_nonneg_left hcd hc.le]
  have h₁ := mul_le_mul_of_nonneg_left ham (sub_nonneg.mpr hd)
  have h₂ : (c*(1-d*S))^2 < (S-1)^2 := by
    linarith only [test,h₁,hxy,congrArg (fun u : ℝ => (c^2*d^2)*u) hxy]
  by_contra! H
  have low : S-1 ≤ c*(1-d*S) := by linarith
  have pos : 0 ≤ S-1 := by linarith
  have upper := mul_self_le_mul_self pos low
  nlinarith

/-- The quadratic used when exactly one parent needs compensation. -/
theorem parent_charge (X : ℝ) (hx : 0 ≤ X) :
    18*X - 2 ≤ (9/10 : ℝ) * X^2 * (45 + 25*X) := by
  nlinarith [sq_nonneg (9*X-2),mul_nonneg (sq_nonneg X) hx]

/-- A symmetric edge multiplicity matrix. Summing the neighbor
charges counts each vertex exactly four times. -/
theorem share_sum {ι : Type*} [Fintype ι] (w : ι → ι → ℝ)
    (flip : ∀ i j, w i j = w j i) (g due : ι → ℝ)
    (localSum : ∀ i, 2 * due i ≤ (4 - ∑ j, w i j)*g i + ∑ j, w i j*g j) :
    ∑ i, due i ≤ ∑ i, 2*g i := by
  have z := sum_le_sum (s := (univ : Finset ι)) (fun i _ => localSum i)
  have eq : (∑ i, ∑ j, w i j*g j) = ∑ i, (∑ j, w i j)*g i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [flip i j]
  simp_rw [sub_mul] at z
  rw [sum_add_distrib,sum_sub_distrib,eq] at z
  simp only [← mul_sum] at z ⊢
  linarith

#print axioms pair_product
#print axioms triple_product
#print axioms product_threshold
#print axioms parent_charge
#print axioms share_sum
end IrvingLeather.Neighbor
