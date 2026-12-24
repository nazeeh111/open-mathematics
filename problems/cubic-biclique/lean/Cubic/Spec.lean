import Cubic.SpecAverage
import Cubic.SpecTilt

/-!
# Upper bound for the mean wheel partition function

Write A for the weighted centred kernel and s = tr(A⁴). The proof uses
t = s^(1/4) in place of the largest eigenvalue. Cauchy–Schwarz gives
a uniform row variance bound of t, hence tr(A²) ≤ t. Interpolation then
gives tr(A⁶) ≥ t³ s. The argument never needs strictly positive masses.
-/

noncomputable section
namespace Cubic

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

namespace Spec

lemma mean_four_upper {T : Matrix S S ℝ} {m : S → ℝ}
    (h : QuadPos T) (hT : Tᵀ = T) (hd : ∀ i, T i i ≤ 1)
    (hm : ∀ i, 0 ≤ m i) (hp : ∑ i, m i = 1) (hr : ∀ i, ∑ j, m j * T i j = 0) :
    (∑ x, m x * trace ((weighted m T * (1 + deviation T x)) ^ 4)) ≤
      wheelCoefficient * trace (weighted m T ^ 4) := by
  let A := weighted m T
  let P := 1 - proj m
  let F := deviation T
  have hA : Aᵀ = A := weighted_symm hT m
  have hP : Pᵀ = P := by rw [show P = 1 - proj m from rfl, transpose_sub,
    transpose_one, proj_symm]
  have h₂ : P * P = P := by
    rw [show P = 1 - proj m from rfl, sub_mul, one_mul, mul_sub, mul_one,
      proj_mul_self hm hp, sub_self, sub_zero]
  have hAP : A * P = A := by
    change weighted m T * (1 - proj m) = _
    rw [mul_sub, mul_one, weighted_mul_proj hm hr, sub_zero]
  have hPA : P * A = A := by
    have e := congrArg Matrix.transpose hAP
    rwa [transpose_mul, hA, hP] at e
  have hF (x : S) : (F x)ᵀ = F x := by simp [F, deviation]
  have hc (x : S) : Contract (F x) := by
    apply contract_diag
    intro i
    rw [neg_sq]
    exact entry_sq_le h hT hd x i
  let t := Real.sqrt (Real.sqrt (trace (A ^ 4)))
  have hs : 0 ≤ trace (A ^ 4) := even_trace_nonneg hA 2
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hst : t ^ 4 = trace (A ^ 4) := by
    dsimp only [t]
    rw [show 4 = (2 : ℕ) * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hs]
  have hv := variance_upper h hT hd hm ht hst
  have htr := trace_two_upper h hT hd hm hp ht hst
  have h₆ := trace_six_lower hA ht hst htr
  calc
    _ ≤ ∑ x, m x * (trace (A ^ 4) + 4 * trace (A ^ 4 * (P * F x * P)) +
        11 * trace (A ^ 4 * (P * F x * P) ^ 2)) := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left
        (compression_upper hA hP h₂ hAP hPA (hF x) (hc x)) (hm x)
    _ ≤ trace (A ^ 4) + 11 * (t * trace (A ^ 4) - trace (A ^ 6)) :=
      mean_compressed (F := F) (U := proj m) hp hA hAP hPA h₂ rfl
        (mean_deviation hT hr) (mean_deviation_proj hm hT) (mean_deviation_sq hT m) hv
    _ ≤ _ := moment_scalar hs ht h₆

lemma tilt_diagonal {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ) (x : S) :
    rootDiag (W x) ^ 2 = 1 + deviation (centered W) x := by
  rw [rootDiag_sq (h.nonneg x), deviation]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [add_apply, diagonal_apply_eq, diagonal_apply_eq, one_apply_eq, centered, of_apply]
    ring
  · simp [hij, diagonal_apply_ne _ hij, one_apply]

end Spec

open Spec

/-- The explicit upper bound 1 + C s in Proposition 3.1. -/
noncomputable def wheelEnvelope (W : Matrix S S ℝ) (μ : S → ℝ) : ℝ :=
  1 + wheelCoefficient *
    (∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2)

omit [DecidableEq S] in
theorem envelope_pos {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ) :
    0 < wheelEnvelope W μ := by
  have hc : 0 ≤ wheelCoefficient := by unfold wheelCoefficient; positivity
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc
    (sum_nonneg fun i _ => mul_nonneg (h.mass i)
      (sum_nonneg fun j _ => mul_nonneg (h.mass j) (sq_nonneg _))))

omit [DecidableEq S] in
theorem envelope_le {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ) :
    wheelEnvelope W μ ≤ 1 + (16 / 3 : ℝ) *
      (∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right coefficient_lt.le
    (sum_nonneg fun i _ => mul_nonneg (h.mass i)
      (sum_nonneg fun j _ => mul_nonneg (h.mass j) (sq_nonneg _))))

/-- The mean wheel estimate with the coefficient from Proposition 3.1. -/
theorem wheel_upper_exact {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ) :
    (∑ x, μ x * wheel W μ x) ≤ wheelEnvelope W μ := by
  unfold wheelEnvelope
  rw [← weighted_trace_four h.mass (centered_symm h)]
  calc
    _ ≤ ∑ x, μ x * (1 + trace ((weighted μ (centered W) *
          (1 + deviation (centered W) x)) ^ 4)) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (h.mass x)
      rw [← tilt_diagonal h x, ← sandwich_four]
      exact wheel_pointwise h x
    _ = 1 + ∑ x, μ x * trace ((weighted μ (centered W) *
          (1 + deviation (centered W) x)) ^ 4) := by
      simp only [mul_add, mul_one, sum_add_distrib, h.prob]
    _ ≤ _ := add_le_add le_rfl
      (mean_four_upper h.psd (centered_symm h) (centered_diag h) h.mass h.prob (centered_row h))

/-- The wheel is a tilted K₂,₂. Averaging its centre costs at most
sixteen thirds of the fourth centred moment above one. -/
theorem wheel_upper {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ) :
    (∑ x, μ x * wheel W μ x) ≤ 1 + (16 / 3 : ℝ) *
      (∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2) := by
  exact (wheel_upper_exact h).trans (envelope_le h)

end Cubic
