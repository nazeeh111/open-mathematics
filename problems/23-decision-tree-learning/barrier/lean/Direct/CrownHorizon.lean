import Direct.CrownDiscount

/-! A single explicit truncation of any fresh adaptive prediction strategy. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

open Direct.Fan

theorem power_pair {a c k : ℕ} (bound : (a+1 ≤ k ∧ c ≤ k) ∨ (a ≤ k ∧ c+1 ≤ k)) :
    2 * ((2:ℚ)^a + 2^c) ≤ 3 * 2^k := by
  have mono : ∀ i : ℕ, i ≤ k → (2:ℚ)^i ≤ 2^k :=
    fun _ v => pow_le_pow_right₀ (by norm_num) v
  rcases bound with h|h
  · have x := mono _ h.1
    have y := mono _ h.2
    rw [pow_succ] at x
    linarith
  have x := mono _ h.1
  have y := mono _ h.2
  rw [pow_succ] at y
  linarith

variable {I : Type} [DecidableEq I] [Fintype I]

theorem adaptive_error {t : Fan.DT I} {n k : ℕ} (est : Predict n k t)
    (ok : fresh t) : loss (trim n t) t ≤ 2^k * Fan.scale I n := by
  induction est with
  | cutoff k t =>
    have l : loss (trim 0 t) t ≤ ∑ _x : Input I, (1:ℚ) := by
      apply sum_le_sum
      intro _ _
      split <;> norm_num
    have p : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    simp [Fan.scale] at l ⊢
    exact le_trans l (le_mul_of_one_le_left (by positivity) p)
  | leaf =>
    simp [trim,loss,UniformBarrier.Tree.run,Fan.scale]
    positivity
  | @ask n k i l r a c _ _ bound left right =>
    have e := loss_split ok n
    rw [fresh] at ok
    have q := add_le_add (left ok.2.2.1) (right ok.2.2.2)
    rw [← add_mul,← e] at q
    have p := mul_le_mul_of_nonneg_right (power_pair bound)
      (show 0 ≤ Fan.scale I n by unfold Fan.scale; positivity)
    have rate : Fan.scale I (n+1) = Fan.scale I n * (3/4) := by
      unfold Fan.scale
      rw [pow_succ,mul_assoc]
    rw [rate]
    linarith

theorem adaptive_trim {t : Fan.DT I} {k m : ℕ} {e : ℚ}
    (est : Predict (3*(k+m)) k t) (ok : fresh t)
    (accuracy : (1/2:ℚ)^m ≤ e) :
    let n := 3*(k+m)
    (trim n t).leaves ≤ 2^n ∧ loss (trim n t) t ≤ (Fintype.card (Input I) : ℚ) * e := by
  refine ⟨trim_size _ _, (adaptive_error est ok).trans ?_⟩
  unfold Fan.scale
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((cube_rate k m).trans accuracy) (by positivity)

end Direct.Crown
