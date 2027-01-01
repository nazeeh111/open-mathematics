import Monotone.WeightedIncidence

/-! Weighted degree classes and a comparison between the two scores.
The probabilistic inputs below are inequalities about counts or masses.
They must be established for the random transcript in the paper. -/
namespace CubeTree.Frequency
open Finset
variable {I : Type}

theorem mixture (D : Finset I) (hits total weight : I → ℚ) (p : ℚ)
    (w : ∀ i ∈ D, 0 ≤ weight i)
    (localBound : ∀ i ∈ D, hits i ≤ p*total i) :
    (∑ i ∈ D, weight i * hits i) ≤ p*(∑ i ∈ D, weight i * total i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm p]
  exact mul_le_mul_of_nonneg_left (localBound i hi) (w i hi)

/-- Iterating the factor 5/6 applies to each positive degree. -/
theorem compose (j : ℕ) (hits : ℚ) (a b : ℚ)
    (A : hits ≤ (5/6)^j * a) (B : a ≤ 5/6*b) :
    hits ≤ (5/6)^(j+1)*b := by
  rw [pow_succ, mul_assoc]
  exact le_trans A
    (mul_le_mul_of_nonneg_left B (pow_nonneg (by norm_num) _))

/-- The factor two also leaves room for the 2^-k losses. -/
theorem spread (j : ℕ) (large : 20 ≤ j) :
    2*(257/256:ℚ)*(5/6)^j < (7/8)^j ∧
      (257/256:ℚ)*(6/7)^j < (7/8)^j := by
  induction j,large using Nat.le_induction with
  | base => exact ⟨by norm_num,by norm_num⟩
  | succ j _ ih =>
    rw [pow_succ, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    have pos := pow_nonneg (by norm_num : (0:ℚ) ≤ 7/8) j
    constructor <;> linarith [ih.1,ih.2]

theorem compareMass {a b x y t r : ℚ}
    (inside : a ≤ t*b) (loss : x ≤ a/256) (enough : b ≤ y)
    (pos : 0 < b) (gamma : 0 ≤ r) (strict : 257/256*t < r) :
    a+x < r*y := by
  linarith [mul_lt_mul_of_pos_right strict pos,
    mul_le_mul_of_nonneg_left enough gamma]

/-- Paley--Zygmund arithmetic using a normalized fourth-moment input. -/
theorem fairTail (v p : ℚ)
    (variance : 7/8 ≤ v) (moment : (v-1/4)^2 ≤ 3*v^2*p) :
    25/147 ≤ p := by
  have a : 0 < v := by linarith
  have aux : 25/49*v^2 ≤ (v-1/4)^2 := by
    linarith [mul_nonneg (show 0 ≤ v-1/4-5/7*v by linarith)
      (show 0 ≤ v-1/4+5/7*v by linarith)]
  by_contra! h
  linarith [mul_lt_mul_of_pos_left h (mul_pos a a)]

/-- Conditional error on an event of probability at least one half,
then a disagreement bound with the simulated predictor. -/
theorem depthMass (p e bad deep correctable : ℚ)
    (tails : 25/147 ≤ p) (cost : p/4 ≤ e)
    (disagree : e ≤ correctable+bad+deep)
    (rare : bad ≤ 1/256) (accurate : correctable ≤ 1/64) :
    1/64 ≤ deep := by linarith

theorem frontier (q leaves : ℕ) (d : 6 ≤ q)
    (mass : 2^q ≤ 64*leaves) :
    2^(q-6) ≤ leaves := by
  rw [show q = 6+(q-6) by omega,pow_add] at mass
  norm_num at mass
  omega

end CubeTree.Frequency
