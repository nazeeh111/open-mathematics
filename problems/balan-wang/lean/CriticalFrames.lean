import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite inequalities used in the deterministic bound. The indices H,J represent the two
successive ranks. The geometric hypotheses are inputs, not independent declarations
of theorems about arbitrary matrices.
-/

namespace CriticalFrames
open Finset

/-- The supporting line at h=1 of N/h - 2 h, without division. -/
theorem tangent (N h y : ℝ) (hn : 0 ≤ N) (hh : 0 < h)
    (hc : N - 2*h^2 ≤ h*y) :
    N - 2 + (N+2)/2 * (1 - h^2) ≤ y := by
  apply le_of_mul_le_mul_left _ hh
  have h₁ := mul_nonneg hn (mul_nonneg (sq_nonneg (h-1)) (show 0 ≤ h+2 by linarith))
  have h₂ := mul_nonneg hh.le (sq_nonneg (h-1))
  linarith only [hc, h₁, h₂]

/-- A normalized list of square roots of nearest angular gaps has squared norm
at most its length. The hypothesis on y follows from the chord bound for cosine. -/
theorem angular_sum {ι : Type*} (s : Finset ι) (N : ℝ) (h y : ι → ℝ)
    (card : (s.card : ℝ) = N) (hn : 0 ≤ N)
    (hp : ∀ i ∈ s, 0 < h i)
    (length : ∑ i ∈ s, h i ^ 2 ≤ N)
    (chord : ∀ i ∈ s, N - 2 * h i ^ 2 ≤ h i * y i) :
    N * (N-2) ≤ ∑ i ∈ s, y i := by
  have hsum := sum_le_sum (s := s) (fun i hi => tangent N (h i) (y i) hn (hp i hi) (chord i hi))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_sub_distrib,
      sum_const, nsmul_eq_mul, card, mul_one] at hsum
  have hprod := mul_nonneg (show 0 ≤ (N+2)/2 by linarith) (sub_nonneg.mpr length)
  linarith only [hsum, hprod]

variable {α β : Type*}

/-- Weighted two-stage Cauchy-Schwarz for an array of incidences. -/
theorem incidence (H : Finset α) (J : Finset β) (d : β → ℝ)
    (a u : α → β → ℝ) :
    (∑ i ∈ H, ∑ j ∈ J, d j * (a i j * u i j)) ^ 2 ≤
      (∑ j ∈ J, d j ^ 2) *
        ∑ i ∈ H, ∑ j ∈ J, a i j ^ 2 * (∑ k ∈ H, u k j ^ 2) := by
  rw [sum_comm, sum_comm (s := H) (t := J)]
  simp_rw [← mul_sum, ← sum_mul]
  refine (sum_mul_sq_le_sq_mul_sq J d (fun j => ∑ i ∈ H, a i j * u i j)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum (fun j _ => sum_mul_sq_le_sq_mul_sq H (fun i => a i j) (fun i => u i j)))
    (sum_nonneg (fun j _ => sq_nonneg (d j)))

/-- Here e and d are the two row volumes. T is a lower bound for the normalized
angular sum, and K bounds the weighted upper estimate in each two-plane. -/
theorem transfer (H : Finset α) (J : Finset β) (e : α → ℝ) (d : β → ℝ)
    (a u : α → β → ℝ) (T K L : ℝ)
    (he : 0 < ∑ i ∈ H, e i ^ 2) (ht : 0 ≤ T)
    (angular : ∀ i ∈ H, T * e i ^ 2 ≤ ∑ j ∈ J, d j * (a i j * u i j))
    (envelope : ∀ i ∈ H, (∑ j ∈ J, a i j ^ 2 * (∑ k ∈ H, u k j ^ 2)) ≤
       K * L^2 * e i ^ 2) :
    T^2 * (∑ i ∈ H, e i ^ 2) ≤ K * L^2 * (∑ j ∈ J, d j ^ 2) := by
  have lo := sum_le_sum angular
  have hi := sum_le_sum envelope
  rw [← mul_sum] at lo hi
  have a₀ := mul_nonneg ht he.le
  have top := mul_le_mul_of_nonneg_left hi (sum_nonneg (s := J) (fun j _ => sq_nonneg (d j)))
  have both := (pow_le_pow_left₀ a₀ lo 2).trans ((incidence H J d a u).trans top)
  apply le_of_mul_le_mul_right _ he
  calc
    _ = (T * ∑ i ∈ H, e i ^ 2) ^ 2 := by ring
    _ ≤ _ := both
    _ = _ := by ring

end CriticalFrames

#print axioms CriticalFrames.angular_sum
#print axioms CriticalFrames.incidence
#print axioms CriticalFrames.transfer
