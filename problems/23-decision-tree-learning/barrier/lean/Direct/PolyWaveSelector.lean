import Direct.PolyWave

/-!
# Bounded selector for a load interval

The iterated quadratic has a peak near zero. Scaling the input to move
that peak to one gives a polynomial bounded between zero and one on a
long interval. Its squared degree grows at most linearly with the load.
-/

open Polynomial
namespace Direct.PolySign

private theorem wave_precompose (k : ℕ) (x : ℝ) :
    (wave (k + 1)).eval x = (wave k).eval (4 * (x * (1 - x))) := by
  induction k with
  | zero => simp [wave]
  | succ k ih => rw [wave_eval_succ (k + 1), ih, wave_eval_succ k]

/-- One step of the peak estimate. Clearing denominators reduces it to
`36 * (r - 1) ≥ 0`. -/
private theorem peak_step {r : ℝ} (hr : 1 ≤ r) :
    3 / (r + 2) ≤ 4 * (3 / (4 * r + 2) * (1 - 3 / (4 * r + 2))) := by
  have hr₁ : 0 < r + 2 := by linarith
  have hr₂ : 0 < 4 * r + 2 := by linarith
  rw [← div_self hr₂.ne', ← sub_div, div_mul_div_comm, ← mul_div_assoc,
    div_le_div_iff₀ hr₁ (mul_pos hr₂ hr₂)]
  nlinarith

/-- A point mapping to one in the indicated interval. -/
private theorem wave_peak (k : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 3 / (4 ^ k + 2) ∧ (wave k).eval t = 1 := by
  induction k with
  | zero => exact ⟨1, by norm_num, by norm_num, by simp [wave]⟩
  | succ k ih =>
    obtain ⟨t, ht, ht', hpeak⟩ := ih
    rw [pow_succ' (4 : ℝ)]
    have hc : Continuous (fun x : ℝ => 4 * (x * (1 - x))) :=
      continuous_const.mul (continuous_id.mul (continuous_const.sub continuous_id))
    have preimage : ∃ x ∈ Set.Icc (0 : ℝ) (3 / (4 * 4 ^ k + 2)), 4 * (x * (1 - x)) = t := by
      apply intermediate_value_Icc (by positivity) hc.continuousOn
      exact ⟨by simpa using ht, ht'.trans (peak_step (one_le_pow₀ (by norm_num)))⟩
    obtain ⟨x, hx, he⟩ := preimage
    exact ⟨x, hx.1, hx.2, by rw [wave_precompose, he, hpeak]⟩

private theorem wave_scale (L : ℕ) (h : 1 ≤ L) :
    ∃ k : ℕ, 3 * L ≤ 4 ^ k ∧ 4 ^ k ≤ 12 * L := by
  have ex : ∃ k : ℕ, 3 * L ≤ 4 ^ k :=
    ⟨3 * L, (Nat.lt_pow_self (by decide : 1 < 4)).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases hk : Nat.find ex with
  | zero => rw [pow_zero]; omega
  | succ n =>
    have hn := Nat.find_min ex (show n < Nat.find ex by omega)
    rw [pow_succ]
    omega

/-- The selector sends zero and one to themselves and the load interval
`[0,L]` into `[0,1]`, with a squared degree bound of `12 * L`. -/
theorem selector_exists (L : ℕ) (h : 1 ≤ L) :
    ∃ (m : ℕ) (q : Polynomial ℝ), 1 ≤ m ∧ m ^ 2 ≤ 12 * L ∧ q.natDegree ≤ m ∧
      q.eval 0 = 0 ∧ q.eval 1 = 1 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ L → 0 ≤ q.eval x ∧ q.eval x ≤ 1 := by
  obtain ⟨k, hmin, hmax⟩ := wave_scale L h
  obtain ⟨t, ht, ht', hpeak⟩ := wave_peak k
  refine ⟨2 ^ k, (wave k).comp (C t * X), Nat.one_le_pow _ _ (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_right_comm]
    exact hmax
  · have hd : (C t * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (wave_degree k) hd).trans (by simp))
  · simp [eval_comp, wave_eval_zero]
  · simp [eval_comp, hpeak]
  · intro x hx hx'
    rw [eval_comp, eval_mul, eval_C, eval_X]
    refine wave_range k (mul_nonneg ht hx) ?_
    have hL : (3 : ℝ) * L ≤ 4 ^ k := by exact_mod_cast hmin
    calc
      t * x ≤ t * L := mul_le_mul_of_nonneg_left hx' ht
      _ ≤ 3 / (4 ^ k + 2) * L := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)
      _ = 3 * L / (4 ^ k + 2) := div_mul_eq_mul_div _ _ _
      _ ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith

end Direct.PolySign
