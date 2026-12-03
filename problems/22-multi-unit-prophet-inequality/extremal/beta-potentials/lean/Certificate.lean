import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Prophet58.BetaPotentials

/-- A finite weighted envelope is bounded by any choice of rows. At a
point where those rows attain the envelope this bound is exact. -/
theorem supporting_rows {I J X : Type*} [Fintype I]
    (mass : I → ℝ) (row : I → J → X → ℝ) (value : I → X → ℝ)
    (chosen : I → J) (reference x : X) (hmass : ∀ i, 0 ≤ mass i)
    (hbound : ∀ i j, value i x ≤ row i j x)
    (hactive : ∀ i, value i reference = row i (chosen i) reference) :
    (∑ i, mass i * value i x) ≤ ∑ i, mass i * row i (chosen i) x ∧
      (∑ i, mass i * value i reference) = ∑ i, mass i * row i (chosen i) reference := by
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hbound i (chosen i)) (hmass i)
  · simp only [hactive]

/-- Weighted affine rows use only the mass and first moment of each
region. The supporting bound remains valid with exact supplied moments. -/
theorem supporting_moments {I T : Type*} [Fintype I] [Fintype T]
    (w : I → T → ℝ) (q : T → ℝ) (value : I → T → ℝ)
    (A B mass moment : I → ℝ) (hw : ∀ i t, 0 ≤ w i t)
    (hrow : ∀ i t, value i t ≤ A i + q t * B i)
    (hmass : ∀ i, (∑ t, w i t) = mass i)
    (hmoment : ∀ i, (∑ t, w i t * q t) = moment i) :
    (∑ i, ∑ t, w i t * value i t) ≤
      ∑ i, (mass i * A i + moment i * B i) := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ t, w i t * (A i + q t * B i) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hrow i t) (hw i t)
    _ = _ := by
      rw [← hmass, ← hmoment]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

/-- The root coordinate is fixed at one. Ordinary coordinates lie in
[0, ceiling]. Subtracting feasible constraint rows with nonnegative
multipliers leaves the residual upper bound used by the replay. -/
theorem residual_bound {I J : Type*} [Fintype I] [Fintype J]
    (g x ceiling : I → ℝ) (A : J → I → ℝ) (rootRow y : J → ℝ) (root : ℝ)
    (hbox : ∀ i, 0 ≤ x i ∧ x i ≤ ceiling i)
    (hy : ∀ j, 0 ≤ y j)
    (hfeasible : ∀ j, rootRow j + ∑ i, A j i * x i ≤ 0) :
    root + ∑ i, g i * x i ≤
      (root - ∑ j, y j * rootRow j) +
        ∑ i, max 0 (g i - ∑ j, y j * A j i) * ceiling i := by
  let residual (i : I) := g i - ∑ j, y j * A j i
  have hrows : (∑ j, y j * (rootRow j + ∑ i, A j i * x i)) ≤ 0 := by
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hy j) (hfeasible j)
  have htranspose :
      (∑ j, y j * (rootRow j + ∑ i, A j i * x i)) =
        (∑ j, y j * rootRow j) + ∑ i, (∑ j, y j * A j i) * x i := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, ← mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => y j * A j i * x i)]
  have hlocal : ∀ i, residual i * x i ≤ max 0 (residual i) * ceiling i := by
    intro i
    calc
      _ ≤ max 0 (residual i) * x i :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hbox i).1
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbox i).2 (le_max_left _ _)
  calc
    _ = (root - ∑ j, y j * rootRow j) + (∑ i, residual i * x i) +
        (∑ j, y j * (rootRow j + ∑ i, A j i * x i)) := by
      rw [htranspose]
      simp only [residual, sub_mul, Finset.sum_sub_distrib]
      ring
    _ ≤ (root - ∑ j, y j * rootRow j) + (∑ i, residual i * x i) := by
      exact add_le_of_nonpos_right hrows
    _ ≤ _ := add_le_add_left (Finset.sum_le_sum fun i _ => hlocal i) _

#print axioms supporting_rows
#print axioms supporting_moments
#print axioms residual_bound

end Prophet58.BetaPotentials
