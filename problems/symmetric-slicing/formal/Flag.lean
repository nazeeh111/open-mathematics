import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted second moments along a flag of subspaces.

The cumulative quantities p and q are real sequences, both starting at zero.
In the application p is observed projected energy and q is the cumulative
upper bound for stable factors. Their geometric comparison is an input.
The normalized covariance is an actual positive definite matrix.
-/

namespace Slicing.Flag
open Finset Matrix
noncomputable section

/-- Reweight the successive increments of a sequence of energies. -/
def energy (n : ℕ) (w p : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, w i * (p (i+1) - p i)

theorem summation (n : ℕ) (w p : ℕ → ℝ) :
    energy n w p =
      (∑ i ∈ range n, (w i - w (i+1))*p (i+1)) + w n*p n - w 0*p 0 := by
  unfold energy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

theorem weighted_difference (n : ℕ) (w p q : ℕ → ℝ)
    (h0 : p 0 = q 0) (hl : w n = 0) :
    energy n w q - energy n w p =
      ∑ i ∈ range n, (w i - w (i+1)) * (q (i+1) - p (i+1)) := by
  rw [summation, summation, h0, hl]
  simp only [mul_sub, zero_mul, add_zero, sum_sub_distrib]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Exact determinant deficit as the sum of eigenvalue losses and prefix losses. -/
theorem deficit (hA : A.PosDef) (n : ℕ) (w p q : ℕ → ℝ)
    (h0 : p 0 = q 0) (hl : w n = 0)
    (ht : A.trace = energy n w p)
    (hd : (Fintype.card ι : ℝ) = energy n w q) :
    -Real.log A.det =
      (∑ i, (hA.1.eigenvalues i - 1 - Real.log (hA.1.eigenvalues i))) +
      ∑ j ∈ range n, (w j - w (j+1)) * (q (j+1) - p (j+1)) := by
  have htrace : A.trace = ∑ i, hA.1.eigenvalues i := by
    simpa using hA.1.trace_eq_sum_eigenvalues
  have hdet : A.det = ∏ i, hA.1.eigenvalues i := by
    simpa using hA.1.det_eq_prod_eigenvalues
  rw [hdet, Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne'),
    ← weighted_difference n w p q h0 hl, ← ht, ← hd]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [← htrace]
  ring

theorem flag_det_le_one (hA : A.PosDef) (n : ℕ) (w p q : ℕ → ℝ)
    (h0 : p 0 = q 0) (hl : w n = 0)
    (ht : A.trace = energy n w p)
    (hd : (Fintype.card ι : ℝ) = energy n w q)
    (hw : ∀ i < n, w (i+1) ≤ w i) (hs : ∀ i < n, p (i+1) ≤ q (i+1)) :
    A.det ≤ 1 := by
  have ha : 0 ≤ -Real.log A.det := by
    rw [deficit hA n w p q h0 hl ht hd]
    apply add_nonneg
    · exact sum_nonneg fun i _ =>
        sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i))
    · exact sum_nonneg fun j hj => mul_nonneg
        (sub_nonneg.mpr (hw j (mem_range.mp hj))) (sub_nonneg.mpr (hs j (mem_range.mp hj)))
  by_contra! h
  exact (not_lt.mpr ha) (neg_neg_of_pos (Real.log_pos h))

/-- If the determinant reaches one, every strictly weighted comparison
of cumulative moments has to be sharp. -/
theorem equality_prefix (hA : A.PosDef) (n : ℕ) (w p q : ℕ → ℝ)
    (h0 : p 0 = q 0) (hl : w n = 0)
    (ht : A.trace = energy n w p)
    (hd : (Fintype.card ι : ℝ) = energy n w q)
    (hw : ∀ i < n, w (i+1) < w i) (hs : ∀ i < n, p (i+1) ≤ q (i+1))
    (he : A.det = 1) (j : ℕ) (hj : j < n) :
    p (j+1) = q (j+1) := by
  have h := deficit hA n w p q h0 hl ht hd
  rw [he, Real.log_one, neg_zero] at h
  have nonneg : 0 ≤ ∑ i, (hA.1.eigenvalues i - 1 - Real.log (hA.1.eigenvalues i)) :=
    sum_nonneg fun i _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i))
  have step := single_le_sum
    (f := fun i => (w i - w (i+1)) * (q (i+1) - p (i+1)))
    (s := range n)
    (fun i hi => mul_nonneg (sub_nonneg.mpr (hw i (mem_range.mp hi)).le)
      (sub_nonneg.mpr (hs i (mem_range.mp hi)))) (mem_range.mpr hj)
  apply le_antisymm (hs j hj)
  by_contra! bad
  linarith only [step,h,nonneg,mul_pos (sub_pos.mpr (hw j hj)) (sub_pos.mpr bad)]

#print axioms summation
#print axioms weighted_difference
#print axioms deficit
#print axioms flag_det_le_one
#print axioms equality_prefix
end
end Slicing.Flag
