import Cubic.RateInner

/-!
Convert the squared difference of the two densities to Hellinger loss.
All steps are valid on the support even if some joint entries vanish.
-/
noncomputable section
namespace Cubic.Rate
open Finset Pair Stability

private lemma density_loss {k x b p q : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hxb : k * b = x)
    (h₁ : k * x * p ≤ 23 ^ 2) (h₂ : k * x * q ≤ 16 ^ 2) :
    (x * (p - q)) ^ 2 ≤ 39 ^ 2 * b * (p + q - 2 * Real.sqrt (p * q)) := by
  have he := Real.sq_sqrt (mul_nonneg hp hq)
  have hm : 2 * 16 * 23 * Real.sqrt (p * q) ≤ 16 ^ 2 * p + 23 ^ 2 * q := by
    rw [Real.sqrt_mul hp]
    linarith only [sq_nonneg (16 * Real.sqrt p - 23 * Real.sqrt q),
      Real.sq_sqrt hp,Real.sq_sqrt hq]
  have hs : 0 ≤ p + q - 2 * Real.sqrt (p * q) := by
    rw [Real.sqrt_mul hp]
    linarith only [sq_nonneg (Real.sqrt p - Real.sqrt q),Real.sq_sqrt hp,Real.sq_sqrt hq]
  have hu : k * x * (p + q + 2 * Real.sqrt (p * q)) ≤ 39 ^ 2 := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hm (mul_nonneg hk hx)]
  have hid : (p - q) ^ 2 =
      (p + q + 2 * Real.sqrt (p * q)) * (p + q - 2 * Real.sqrt (p * q)) := by
    linarith only [he]
  calc
    _ = k * x * (p + q + 2 * Real.sqrt (p * q)) * b *
        (p + q - 2 * Real.sqrt (p * q)) := by
      rw [mul_pow,hid]
      have heq : k * b * x = x ^ 2 := by rw [hxb,pow_two]
      rw [← heq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hb) hs

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

private theorem point (h : Normal W μ) {i : S} (hi : 0 < μ i) (j : S) :
    cov W μ i j ^ 2 ≤ 39 ^ 2 * marginal W μ i *
      (conditional W μ i j + marginal W μ j -
        2 * Real.sqrt (conditional W μ i j * marginal W μ j)) := by
  have hk := K_pos h
  have ha := outer_pos h hi
  have hb (x : S) : K W μ * marginal W μ x = outer W μ x :=
    mul_div_cancel₀ _ hk.ne'
  have hd : outer W μ i * conditional W μ i j = joint W μ i j :=
    mul_div_cancel₀ _ ha.ne'
  have hh : cov W μ i j = outer W μ i * (conditional W μ i j - marginal W μ j) := by
    rw [cov,mul_sub,hd,← mul_assoc,hb]
  rw [hh]
  apply density_loss (p := conditional W μ i j) (q := marginal W μ j) hk.le ha.le (marginal_pos h hk hi).le
    (div_nonneg (joint_nonneg h i j) ha.le) (div_nonneg (outer_nonneg h j) hk.le) (hb i)
  · rw [mul_assoc,hd]
    exact (mul_le_mul (K_bounds h).1 (joint_bound h i j) (joint_nonneg h i j)
      (by norm_num)).trans (by norm_num)
  · rw [mul_right_comm,hb]
    exact (mul_le_mul (outer_bound h j) (outer_bound h i) ha.le (by norm_num)).trans (by norm_num)

private theorem row_bound (h : Normal W μ) {i : S} (hi : 0 < μ i) :
    av μ (fun j => cov W μ i j ^ 2) ≤
      6 * 39 ^ 2 * (marginal W μ i - marginal W μ i * gain W μ i) := by
  have hp : av μ (conditional W μ i) = 1 := cond_mean h hi
  have hb : av μ (marginal W μ) = 1 := marginal_mean h (K_pos h)
  refine (av_le h.mass (point h hi)).trans ?_
  rw [av_mul,av_sub,av_add,hp,hb,av_mul]
  have ha : av μ (fun j => Real.sqrt (conditional W μ i j * marginal W μ j)) =
      gain W μ i ^ 3 := (gain_cube h i).symm
  rw [ha]
  have h₁ := (marginal_pos h (K_pos h) hi).le
  have h₂ := gain_nonneg h i
  linarith only [mul_nonneg h₁ (mul_nonneg (sq_nonneg (1 - gain W μ i))
    (show 0 ≤ 2 + gain W μ i by linarith only [h₂]))]

theorem cov_upper (h : Normal W μ) :
    av μ (fun i => av μ (fun j => cov W μ i j ^ 2)) ≤ 6 * 39 ^ 2 * (1 - rho W μ) := by
  have hb : av μ (marginal W μ) = 1 := marginal_mean h (K_pos h)
  change _ ≤ 6 * 39 ^ 2 * (1 - av μ (fun i => marginal W μ i * gain W μ i))
  rw [← hb,← av_sub,← av_mul]
  apply sum_le_sum
  intro i _
  rcases (h.mass i).eq_or_lt with hi|hi
  · simp only [← hi,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (row_bound h hi) hi.le

/-- Lemma 5.1 with no positive-mass assumption on individual spins. -/
theorem quantitative (h : Normal W μ) :
    K W μ ≤ min 16 (1 + 24 * fourth W μ) ∧
      fourth W μ / (150 * 39 ^ 2) ≤ 1 - rho W μ := by
  exact ⟨le_min (K_bounds h).1 (K_bounds h).2, by
    linarith only [fourth_le_cov h,cov_upper h]⟩

end Cubic.Rate
