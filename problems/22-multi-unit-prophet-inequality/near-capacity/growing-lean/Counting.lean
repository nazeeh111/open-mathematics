import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace Prophet58.GrowingRejections

/-- The number of strict decreases from index zero through index n. -/
noncomputable def strictDecreaseCount (v : ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  exact ∑ i ∈ range n, if v (i + 1) < v i then 1 else 0

/-- The signed steps telescope, with intervening increases included. -/
theorem signedTelescope (v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (v i - v (i + 1))) = v 0 - v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

/-- An upper cap on each strictly decreasing step bounds the signed endpoint
drop by that cap times the number of such steps. -/
theorem endpointDrop_le_cap_mul_count (v : ℕ → ℝ) (n : ℕ) (cap : ℝ)
    (hcap : ∀ i < n, v (i + 1) < v i → v i - v (i + 1) ≤ cap) :
    v 0 - v n ≤ cap * (strictDecreaseCount v n : ℝ) := by
  classical
  rw [← signedTelescope, strictDecreaseCount, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases h : v (i + 1) < v i
  · simpa [h] using hcap i (mem_range.mp hi) h
  · simpa [h] using sub_nonpos.mpr (le_of_not_gt h)

/-- A lower certificate on the endpoint drop is also a lower certificate on
the step count multiplied by the per-step cap. -/
theorem dropLower_le_cap_mul_count (v : ℕ → ℝ) (n : ℕ) (cap lower : ℝ)
    (hlower : lower ≤ v 0 - v n)
    (hcap : ∀ i < n, v (i + 1) < v i → v i - v (i + 1) ≤ cap) :
    lower ≤ cap * (strictDecreaseCount v n : ℝ) :=
  hlower.trans (endpointDrop_le_cap_mul_count v n cap hcap)

#print axioms signedTelescope
#print axioms endpointDrop_le_cap_mul_count
#print axioms dropLower_le_cap_mul_count

end Prophet58.GrowingRejections
