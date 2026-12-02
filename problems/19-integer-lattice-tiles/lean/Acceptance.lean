import BallLimit
import GaussianFactorization
import Target

open scoped BigOperators
open IntegerLatticeTiles

example (x : ℝ) (k : ℤ) :
    -(1 / 2) ≤ centered x ∧ centered x < 1 / 2 ∧
      centered (x + k) = centered x ∧ centered x ^ 2 ≤ (x - (k : ℝ)) ^ 2 :=
  ⟨(centered_bounds x).1, (centered_bounds x).2, centered_add_int x k, centered_sq_le x k⟩

example {n : ℕ} (x : Fin n → ℝ) :
    IsLeast (Set.range (fun z : Fin n → ℤ => ∑ i, (x i - (z i : ℝ)) ^ 2))
      (∑ i, centered (x i) ^ 2) :=
  least_squaredDistance x

example {n : ℕ} (z : Fin n → ℤ) :
    (n : ℝ) / 4 ≤ ∑ i, ((1 / 2 : ℝ) - (z i : ℝ)) ^ 2 :=
  quarter_le_half_squaredDistance z

example {n : ℕ} {K : Set (Fin n → ℝ)}
    (cover : ∀ x : Fin n → ℝ, ∃ y ∈ K, ∃ z : Fin n → ℤ,
      ∀ i, x i = y i + (z i : ℝ)) (c : Fin n → ℝ) :
    ∃ y ∈ K, (n : ℝ) / 4 ≤ ∑ i, (y i - c i) ^ 2 :=
  exists_quarter_le_squaredRadius_of_cover cover c

#print axioms centered_bounds
#print axioms centered_eq_self
#print axioms centered_add_int
#print axioms centered_sq_le
#print axioms centered_sq_le_quarter
#print axioms least_squaredDistance
#print axioms nearest_squaredDistance_le
#print axioms quarter_le_half_squaredDistance
#print axioms exists_quarter_le_squaredRadius_of_cover

example {R q : ℝ} (hR : 2 ≤ R) (hq : 0 < q) (hq' : q < 1)
    (entropy : -Real.log q ≤ (1 / 2) * Real.log (R / 2) + 1 / 2 - 1 / R) :
    Real.sqrt 2 < Real.sqrt (2 * (R - 1)) :=
  (sqrt_two_lt_gap_factor hq hq').trans_le (gap_factor_le_sqrt_two_mul_sub_one hR entropy)

#print axioms ratio_ge_two_sub_two_log
#print axioms sqrt_two_lt_gap_factor
#print axioms gap_factor_le_sqrt_two_mul_sub_one

example {N : ℝ → ℝ} {v s q : ℝ}
    (hv : 0 < v) (hs : 0 ≤ s) (hsv : s ≤ v)
    (hconcave : ConcaveOn ℝ (Set.Icc 0 v) N) (hzero : N 0 = v)
    (hendpoint : v * (2 - 2 * Real.log q) ≤ N v) :
    v + (1 - 2 * Real.log q) * s ≤ N s :=
  linear_lower_of_concave hv hs hsv hconcave hzero hendpoint

#print axioms linear_lower_of_concave

example {n : ℕ} (x : Fin n → ℝ) (z : Fin n → ℤ) {β : ℝ} (hβ : 0 < β) :
    Real.exp (-(squaredDistance x z) / (2 * β)) ≤
      Real.exp (-(∑ i, centered (x i) ^ 2) / (2 * β)) :=
  gaussian_kernel_le_centered x z hβ

#print axioms gaussian_kernel_le_centered

open MeasureTheory

example {n : ℕ} {μ : Measure (Fin n → ℝ)} [Measure.IsAddLeftInvariant μ]
    {K : Set (Fin n → ℝ)} {β : ℝ}
    (hβ : 0 < β) (hK : IsAddFundamentalDomain (Fin n → ℤ) K μ)
    (hKm : MeasurableSet K) (hKf : μ K ≠ ⊤) :
    ∫ x in K, gaussianKernel β x ∂μ ≤ ∫ x in centeredCube n, gaussianKernel β x ∂μ :=
  integral_gaussianKernel_le_centeredCube hβ hK hKm hKf

#check NovagaSongQuestion16
#print axioms centeredCube_isAddFundamentalDomain
#print axioms integral_gaussianKernel_le_centeredCube

#print axioms tendsto_ballBound_zero_right
#print axioms sqrt_two_mul_le_of_ballBounds
#print axioms sqrt_two_lt_of_ballBounds

example {v c lower : ℝ} (hv : 0 < v) (hc : 1 < c)
    (h : ∀ s : ℝ, 0 < s → s < v → ballBound v c s ≤ lower) :
    Real.sqrt 2 < lower :=
  sqrt_two_lt_of_ballBounds hv hc h

example {n : ℕ} {K : Set (Fin n → ℝ)} {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hK : IsAddFundamentalDomain (Fin n → ℤ) K volume) (hKm : MeasurableSet K)
    (hKf : volume K ≠ ⊤) (m : Fin n → ℝ) :
    (∫ x in K, a ^ n * gaussianKernel β (x - m)) ≤
      (∫ z in Set.Ico (-(1 / 2) : ℝ) (1 / 2), a * Real.exp (-(z ^ 2) / (2 * β))) ^ n :=
  gaussian_mass_le_interval_pow hβ ha hK hKm hKf m

#print axioms integral_shifted_gaussianKernel_le_centeredCube
#print axioms gaussianKernel_centeredCube_eq_pow
#print axioms gaussian_mass_le_interval_pow
